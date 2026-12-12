"""Fail-closed launch checks and bounded three-arm smoke for Cero 97M."""
import argparse
import gc
import json
import math
import os
from pathlib import Path
import shutil
import statistics
import time


def budget(tokens, micro, context, accum):
    width=micro*context*accum
    steps, tail=divmod(tokens,width)
    return dict(tokens=tokens, tokens_per_update=width, full_steps=steps,
                last_update_targets=tail, updates=steps+int(bool(tail)))


def bpb(nll_sum, scored_bytes):
    if not math.isfinite(nll_sum) or nll_sum < 0 or scored_bytes <= 0:
        raise ValueError("BPB requires summed nats and positive corresponding UTF-8 bytes")
    return nll_sum/(math.log(2)*scored_bytes)


def corpus_issues(root, min_train):
    issues=[]
    if root is None:
        return ["prepared FineWeb2 directory is required"], {}
    try:
        manifest=json.loads((root/'manifest.json').read_text())
        if manifest.get('stage')!='base' or manifest.get('vocab')!=16000:
            issues.append("expected base manifest and vocab 16000")
        sources=manifest.get('sources',[])
        provenance=manifest.get('source_dataset','')
        provenance+=' '+ ' '.join(str(r.get('source','')) for r in sources if isinstance(r,dict))
        if 'fineweb2-hq-plus' not in provenance.lower():
            issues.append("identified FineWeb2-HQ-Plus provenance missing")
        name='tokenizer.model' if manifest.get('tokenizer_backend')=='sentencepiece_bpe' else 'tokenizer.json'
        if not (root/name).is_file():
            issues.append(f"{name} missing")
        sizes=manifest['tokens']
        for part in ('train','valid','test'):
            n=sizes.get(part,0)
            path=root/f'{part}.ids'
            if type(n) is not int or n<(min_train if part=='train' else 1):
                issues.append(f"{part} token count below gate")
            if not path.is_file() or path.stat().st_size!=4*n:
                issues.append(f"{part}.ids and manifest disagree")
        bp_file=root/'bpb_manifest.json'
        if not bp_file.is_file():
            issues.append("held-out byte alignment/BPB manifest missing")
        else:
            bp=json.loads(bp_file.read_text())
            if bp.get('scoring_unit')!='utf8_bytes_excluding_special_tokens':
                issues.append("BPB scoring unit not declared")
            for part in ('valid','test'):
                v=bp.get(part,{})
                if any(type(v.get(k)) is not int or v[k]<=0 for k in ('scored_bytes','scored_targets')):
                    issues.append(f"invalid {part} BPB alignment")
        return issues,sizes
    except (OSError,ValueError,KeyError,AttributeError,TypeError) as e:
        return [f"invalid prepared corpus: {e}"], {}


def run_smoke(a, device, precision):
    import torch
    from torch.nn.functional import cross_entropy
    from nativo.modelo import Config, LM
    from experiments.pair_entropy.paired import Penalty, calibrate, reference_scale, populate
    torch.manual_seed(42)
    spec=Config(**json.loads(Path('config/base-100m.json').read_text())['model'])
    if not 2<=a.context<=spec.context:
        raise ValueError("context is outside Cero limits")
    is_gpu=device.type=='cuda'
    sync=(lambda: torch.cuda.synchronize(device)) if is_gpu else (lambda: None)
    gen=torch.Generator(device='cpu').manual_seed(31415)
    if a.synthetic_cpu:
        sample=torch.randint(spec.vocab,(a.micro,a.context+1),generator=gen).to(device)
        ref=torch.randint(spec.vocab,(2,64),generator=gen).to(device)
    else:
        import numpy as np
        def load(n,offset=0):
            array=np.fromfile(a.data/'train.ids',dtype='<u4',count=n,offset=offset*4)
            if len(array)!=n or int(array.max())>=spec.vocab:
                raise ValueError("invalid token window for hardware smoke")
            return torch.as_tensor(array.astype(np.int64),device=device)
        sample=load(a.micro*(a.context+1)).view(a.micro,a.context+1)
        ref=load(128,a.micro*(a.context+1)).view(2,64)
    rows=[]
    for arm in ('native','entropy','gaussian'):
        torch.manual_seed(42)
        model=LM(spec).to(device)
        if model.parameters_count()!=97_241_856:
            raise RuntimeError("not the expected Cero 97M")
        model.eval()
        m,w,_=calibrate(model,ref)
        sigma=reference_scale(model,ref,m,w)
        mod=Penalty(m,w,0. if arm=='native' else .5,arm)
        model.blocks[5].pair_entropy=mod
        model.train()
        decay=[p for p in model.parameters() if p.ndim>=2]
        other=[p for p in model.parameters() if p.ndim<2]
        opt=torch.optim.AdamW([dict(params=decay,weight_decay=.1),dict(params=other,weight_decay=0.)],
                              lr=3e-4,betas=(.9,.95),foreach=False)
        scale=torch.amp.GradScaler('cuda',enabled=precision=='fp16')
        dtype={'fp16':torch.float16,'bf16':torch.bfloat16,'fp32':torch.float32}[precision]
        if is_gpu:
            torch.cuda.reset_peak_memory_stats(device)
        times=[]
        records=[]
        for j in range(a.updates):
            sync()
            begin=time.monotonic()
            opt.zero_grad(set_to_none=True)
            for k in range(a.accum):
                populate(mod,sample[:,:-1],1_000_001+j*a.accum+k,sigma)
                with torch.autocast(device_type=device.type,dtype=dtype,enabled=precision!='fp32'):
                    logits=model(sample[:,:-1])
                    targets=sample[:,1:].flatten()
                    if logits.shape[:2]!=sample[:,:-1].shape:
                        raise RuntimeError("next-token shapes disagree")
                    loss=cross_entropy(logits.flatten(0,1),targets)
                if not bool(torch.isfinite(loss)):
                    raise RuntimeError("nonfinite smoke loss")
                scale.scale(loss/a.accum).backward()
            scale.unscale_(opt)
            norm=torch.nn.utils.clip_grad_norm_(model.parameters(),1.,error_if_nonfinite=True)
            scale.step(opt)
            scale.update()
            sync()
            elapsed=time.monotonic()-begin
            records.append((float(loss.detach()),float(norm)))
            if j>0 or a.updates==1:
                times.append(elapsed)
        rows.append(dict(arm=arm,loss=records[-1][0],pre_clip_grad_norm=records[-1][1],
                         tokens_per_second=a.micro*a.context*a.accum/statistics.median(times),
                         peak_allocated=(torch.cuda.max_memory_allocated(device) if is_gpu else None)))
        del opt,mod,model,decay,other,logits,loss
        gc.collect()
        if is_gpu:
            torch.cuda.empty_cache()
    return rows


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--data',type=Path)
    p.add_argument('--min-train',type=int,default=1_500_000_000)
    p.add_argument('--tokens',type=int,default=1_000_000_000)
    p.add_argument('--micro',type=int,default=1)
    p.add_argument('--context',type=int,default=1024)
    p.add_argument('--accum',type=int,default=1)
    p.add_argument('--disk-gib',type=int,default=50)
    p.add_argument('--updates',type=int,default=5)
    p.add_argument('--synthetic-cpu',action='store_true',
                   help='only an explicit bounded CPU smoke, never a phase-one launch')
    p.add_argument('--gate-only',action='store_true')
    a=p.parse_args()
    if min(a.tokens,a.min_train,a.micro,a.context,a.accum,a.updates)<1 or a.disk_gib<0:
        p.error('positive budget and batch settings required')
    if a.synthetic_cpu and (a.updates>3 or a.micro*a.context*a.accum>256):
        p.error('CPU smoke limited to three updates of at most 256 targets')
    import torch
    torch.set_num_threads(4)
    device=torch.device('cpu' if a.synthetic_cpu else 'cuda')
    cuda=torch.cuda.is_available() and torch.version.cuda is not None
    errors,counts=corpus_issues(a.data,a.min_train)
    free=shutil.disk_usage(a.data if a.data and a.data.is_dir() else Path.cwd()).free
    if free < a.disk_gib*2**30:
        errors.append('free disk below requested floor')
    if not cuda:
        errors.append('CUDA unavailable on this machine')
    results={'cuda':cuda,'torch':str(torch.__version__),'free_GiB':round(free/2**30,2),
             'budget':budget(a.tokens,a.micro,a.context,a.accum),
             'corpus_counts':counts,'blocked_by':errors,'phase1_started':False}
    print(json.dumps(results,indent=2),flush=True)
    if a.gate_only:
        return 2 if errors else 0
    if errors and not a.synthetic_cpu:
        return 2
    if device.type=='cuda':
        os.environ.setdefault('CUBLAS_WORKSPACE_CONFIG',':4096:8')
    precision=('fp32' if a.synthetic_cpu else 'bf16' if torch.cuda.is_bf16_supported(including_emulation=False) else 'fp16')
    arms=run_smoke(a,device,precision)
    print(json.dumps({'smoke_only':True,'precision':precision,'arms':arms,
                      'compute_only_three_arm_hours_extrapolated_not_a_quote':sum(a.tokens/r['tokens_per_second']/3600 for r in arms) if not a.synthetic_cpu else None},indent=2))
    return 0


if __name__=='__main__':
    raise SystemExit(main())
