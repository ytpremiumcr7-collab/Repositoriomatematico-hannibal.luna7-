"""Paired Cero 97M experiment. Run from the unpacked Cero experiment root."""
from __future__ import annotations
import argparse
import hashlib
import json
import math
import os
import platform
from pathlib import Path
import statistics
import time
from types import SimpleNamespace

import numpy as np
import torch
from torch.nn import functional as F

from experiments.pair_entropy.run import inputs, sample
from nativo.entropia_par import calibrate, entropy_channels, mask_for, strict_softmax
from nativo.modelo import Config, LM

ROOT = Path.cwd()
ARMS = ('native', 'entropy', 'gaussian')
PPL_RATIO_GOAL = .995


class Paused(Exception):
    pass


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


class Penalty(torch.nn.Module):
    """One head, same attention route for all three arms of the primary test."""
    def __init__(self, mean, basis, lam, arm):
        super().__init__()
        self.register_buffer('mean', mean.detach().clone())
        self.register_buffer('basis', basis.detach().clone())
        self.lam, self.arm, self.noise = lam, arm, None
        self.audit, self.last = False, None

    def forward(self, q, k, v, causal):
        qh, kh, vh = (a[:, :1] for a in (q,k,v))
        valid = mask_for(qh,kh,causal)
        with torch.autocast(device_type=q.device.type, enabled=False):
            z = qh.float() @ kh.float().transpose(-1,-2) / math.sqrt(qh.shape[-1])
            z = z.masked_fill(~valid, -torch.inf)
            z = z - z.amax(-1, keepdim=True)  # square causal and cached rows are non-empty
            if self.arm in ('entropy', 'entropy_detached'):
                values = vh.detach() if self.arm == 'entropy_detached' else vh
                h = entropy_channels((values.float()-self.mean)@self.basis)
            elif self.arm == 'gaussian':
                require(self.noise is not None and tuple(self.noise.shape) == (len(v),1,v.shape[-2]),
                        'Gaussian schedule must cover the current key prefix')
                h = self.noise
            elif self.arm == 'native':
                h = torch.zeros_like(vh[...,0])
            else:
                raise ValueError(self.arm)
            p = strict_softmax(z-self.lam*h.unsqueeze(-2),valid)
            yh = (p@vh.float()).to(vh.dtype)
            if self.audit:
                self.last = (strict_softmax(z,valid),p,h,valid,vh)
        if q.shape[1] == 1:
            return yh
        rest = F.scaled_dot_product_attention(q[:,1:],k[:,1:],v[:,1:],is_causal=causal)
        return torch.cat((yh,rest),dim=1)


@torch.no_grad()
def reference_scale(model, x, mean, basis):
    t=x.shape[1]
    y=model.embed(x)
    for block in model.blocks[:5]:
        y=block(y,model.cos[:t],model.sin[:t])
    b=model.blocks[5]
    v=b.qkv(b.n1(y)).view(len(x),t,3,b.h,b.d)[:,:,2,0,:]
    # Freeze on the train-only calibration sample and do not normalize using future keys.
    h=entropy_channels((v.float()-mean)@basis)
    return float(h.std(unbiased=False))


def schedule(i,total,warmup,high,low):
    # Same formula as nativo.entrenar.lr, with warmup set to this run's scale.
    if i < warmup:
        return high*(i+1)/warmup
    return low+.5*(high-low)*(1+math.cos(math.pi*min(1,(i-warmup)/max(1,total-warmup-1))))


def noise(shape, seed, sigma, device):
    u = torch.Generator(device='cpu').manual_seed(seed)
    return (torch.randn(shape, generator=u, device='cpu')*sigma).to(device)


def populate(mod, x, seed, sigma):
    if mod.arm == 'gaussian':
        mod.noise = noise((len(x),1,x.shape[1]),seed,sigma,x.device)


def block_split(arr, seq, n):
    """One seed-independent set of disjoint evenly spaced validation windows."""
    m = len(arr)//(seq+1)
    if n > m:
        raise ValueError('not enough nonoverlapping validation windows')
    idx = np.linspace(0,m-1,n,dtype=np.int64)*(seq+1)
    return torch.as_tensor(np.stack([arr[i:i+seq+1] for i in idx]).astype(np.int64))


@torch.inference_mode()
def evaluate(model, mod, evaluation, sigma, device, bs):
    model.eval()
    rows=[]
    for j,x in enumerate(evaluation.split(bs)):
        x=x.to(device)
        populate(mod,x[:,:-1],2_900_001+j,sigma)
        logits=model(x[:,:-1])
        ce=F.cross_entropy(logits.flatten(0,1),x[:,1:].flatten(),reduction='none')
        rows.extend(ce.view_as(x[:,1:]).double().mean(-1).cpu().tolist())
    model.train()
    require(all(map(math.isfinite,rows)), 'nonfinite validation')
    return {'nll':statistics.fmean(rows),'ppl':math.exp(statistics.fmean(rows)),
            'window_nll':rows,'tokens':evaluation.shape[0]*(evaluation.shape[1]-1)}


@torch.inference_mode()
def mechanism(model, mean, basis, x, sigma, lam):
    model.eval()
    block=model.blocks[5]
    block.pair_entropy=None
    original=model(x)
    base=Penalty(mean,basis,0.,'native')
    block.pair_entropy=base
    ref=model(x)
    rel=float((ref-original).double().norm()/original.double().norm())
    require(rel<1e-4,'zero-penalty parity failed')
    ent=Penalty(mean,basis,lam,'entropy')
    block.pair_entropy=ent; ent.audit=True
    logits=model(x)
    p0,p,h,valid,v=ent.last
    require((p.masked_select(~valid)==0).all() and (p[...,0,:]==p0[...,0,:]).all(),
            'strict causal support failed')
    hh=h.double().unsqueeze(-2)
    d=(hh.expand_as(p).masked_fill(~valid,-torch.inf).amax(-1)
       -hh.expand_as(p).masked_fill(~valid,torch.inf).amin(-1))
    dH=hh-(p0.double()*hh).sum(-1,keepdim=True)
    var=(p0.double()*dH.square()).sum(-1)
    dp=p.double()-p0.double()
    tv=dp.abs().sum(-1)*.5
    witness=(-dp*dH).sum(-1)
    t=lam*d
    lo=var*lam*torch.where(t>0,-torch.expm1(-t)/t,1.)
    hi=var*lam*torch.where(t>0,torch.expm1(t)/t,1.)
    tv_cap=torch.tanh(t/4)
    require(torch.isfinite(witness).all() and (witness>=lo-2e-6).all()
            and (witness<=hi+2e-6).all() and (tv<=tv_cap+2e-6).all(),
            'entropy witness/TV bound breached')
    changed=x.clone(); cut=x.shape[-1]//2
    changed[:,cut:]=(changed[:,cut:]+1)%model.config.vocab
    require(torch.allclose(model(changed)[:,:cut],logits[:,:cut],atol=2e-5,rtol=2e-5),
            'entropy future-prefix leak')
    gauss=Penalty(mean,basis,lam,'gaussian')
    block.pair_entropy=gauss
    populate(gauss,x,7545,sigma)
    g=model(x)
    require(torch.allclose(model(changed)[:,:cut],g[:,:cut],atol=2e-5,rtol=2e-5),
            'Gaussian future-prefix leak')
    # Match actual cache semantics: a key keeps its one draw across decoding steps.
    full_noise=gauss.noise
    gauss.noise=full_noise[...,:cut]
    last,cache=model.cached(x[:,:cut])
    errs=[float((last-g[:,cut-1:cut]).double().norm()/g[:,cut-1:cut].double().norm())]
    for j in range(cut,min(cut+4,x.shape[-1])):
        gauss.noise=full_noise[...,:j+1]
        last,cache=model.cached(x[:,j:j+1],cache)
        errs.append(float((last-g[:,j:j+1]).double().norm()/g[:,j:j+1].double().norm()))
    require(max(errs)<1e-4,'Gaussian KV mismatch')
    def relnorm(a,b):
        return float(a.norm()/b.norm().clamp_min(1e-30))
    return {
        'lambda_zero_relative_logits':rel,'max_random_kv_relative_logits':max(errs),
        'future_weight_max':0.,'relative_delta_p_l2':relnorm(dp,p0.double()),
        'max_tv':float(tv.max()),'max_tv_cap_observed':float(tv_cap.max()),
        'relative_delta_y_l2':relnorm(dp@v.double(),p0.double()@v.double()),
        'relative_delta_logits_l2':relnorm((logits-ref).double(),ref.double()),
        'mean_entropy_witness':float(witness.mean()),
        'minimum_resolvable_witness_rows':int((lo>2e-6).sum()),
        'parity_and_bounds_pass':True}


def atomic_json(path,data):
    tmp=path.with_suffix('.tmp')
    tmp.write_text(json.dumps(data,allow_nan=False,indent=2)+'\n')
    os.replace(tmp,path)


def run_arm(a,c,train,evaluation,seed,arm,result_dir):
    torch.manual_seed(seed)
    model=LM(c).to(a.device)
    require(model.parameters_count()==97_241_856, 'unexpected model size')
    cal,_=sample(train,8,128,seed+1,a.device)
    model.eval()
    mean,basis,eigs=calibrate(model,cal[:,:-1])
    sigma=reference_scale(model,cal[:,:-1],mean,basis)
    require(sigma>0 and math.isfinite(sigma),'degenerate calibration')
    inspection=None
    if arm=='native':
        verify,_=sample(train,2,64,seed+2,a.device)
        inspection=mechanism(model,mean,basis,verify[:,:-1],sigma,a.lam)
    mod=Penalty(mean,basis,0. if arm=='native' else a.lam,arm)
    model.blocks[5].pair_entropy=mod
    require(model.parameters_count()==97_241_856, 'penalty added parameters')
    params=list(model.parameters())
    opt=torch.optim.AdamW([{'params':[p for p in params if p.ndim>=2],'weight_decay':a.decay},
                           {'params':[p for p in params if p.ndim<2],'weight_decay':0.}],
                          lr=a.lr,betas=(.9,.95),foreach=False)
    initial=evaluate(model,mod,evaluation,sigma,a.device,a.eval_batch)
    status={'arm':arm,'seed':seed,'sigma_init_train':sigma,'initial':initial,'steps':[],
            'parameters':model.parameters_count(),'audit':inspection,'pca_eigenvalues':eigs.tolist()}
    log=result_dir/f'{seed}-{arm}.json'
    ckpt=result_dir/f'{seed}-{arm}.pt'
    start=0
    if a.resume and ckpt.exists():
        # Only load trusted local checkpoints from this run. No arbitrary pickle.
        state=torch.load(ckpt,map_location='cpu',weights_only=True)
        require(state['seed']==seed and state['arm']==arm and state['protocol']==a.signature,
                'checkpoint protocol mismatch')
        model.load_state_dict(state['model'])
        opt.load_state_dict(state['optimizer'])
        status=state['status']
        start=len(status['steps'])
        del state
    atomic_json(log,status)
    def checkpoint():
        tmp=ckpt.with_suffix('.pt.tmp')
        torch.save({'model':model.state_dict(),'optimizer':opt.state_dict(),'seed':seed,
                    'arm':arm,'status':status,'protocol':a.signature},tmp)
        os.replace(tmp,ckpt)
    stop=a.steps if a.max_steps_this_run is None else min(a.steps,start+a.max_steps_this_run)
    for i in range(start,stop):
        batch_seed=(seed+1000+i if a.batch_schedule=='legacy-shift'
                    else int(np.random.SeedSequence([seed,1000,i]).generate_state(1,dtype=np.uint64)[0]))
        x,_=sample(train,a.micro_batch,a.seq,batch_seed,a.device)
        populate(mod,x[:,:-1],90_000_001+seed*1_000_003+i,sigma)
        if a.device.type=='cuda': torch.cuda.synchronize(a.device)
        tick=time.monotonic()
        opt.zero_grad(set_to_none=True)
        l=F.cross_entropy(model(x[:,:-1]).flatten(0,1),x[:,1:].flatten())
        l.backward()
        gn=torch.nn.utils.clip_grad_norm_(params,a.clip,error_if_nonfinite=True)
        rate=schedule(i,a.steps,a.warmup,a.lr,a.lr_min)
        for pg in opt.param_groups:
            pg['lr']=rate
        opt.step()
        if a.device.type=='cuda': torch.cuda.synchronize(a.device)
        status['steps'].append({'n':i+1,'training_nll':float(l.detach()),'grad_norm':float(gn),
                                'lr':rate,'tokens':a.seq*a.micro_batch,'seconds':time.monotonic()-tick})
        atomic_json(log,status)
        if a.checkpoint_every and ((i+1)%a.checkpoint_every==0 or i+1==stop):
            checkpoint()
        if (i+1)%5==0 or i+1==a.steps:
            print(seed,arm,i+1,'/',a.steps,'train_nll',round(float(l.detach()),5),flush=True)
    if stop<a.steps:
        raise Paused(f'paused after step {stop} in seed {seed}, arm {arm}')
    opt.zero_grad(set_to_none=True)
    status['final']=evaluate(model,mod,evaluation,sigma,a.device,a.eval_batch)
    atomic_json(log,status)
    print(seed,arm,'valid',status['final']['nll'],flush=True)
    return status


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--data',required=True,type=Path)
    p.add_argument('--out',required=True,type=Path)
    p.add_argument('--steps',type=int,default=30)
    p.add_argument('--seq',type=int,default=128)
    p.add_argument('--eval-windows',type=int,default=32)
    p.add_argument('--eval-batch',type=int,default=4)
    p.add_argument('--micro-batch',type=int,default=1)
    p.add_argument('--seeds',type=int,nargs='+',default=[42,43,44])
    p.add_argument('--batch-schedule',choices=['namespaced','legacy-shift'],default='namespaced')
    p.add_argument('--detached',action='store_true')
    p.add_argument('--lam',type=float,default=.5)
    p.add_argument('--threads',type=int,default=4)
    p.add_argument('--device',type=torch.device,default=torch.device('cpu'))
    p.add_argument('--warmup',type=int)
    p.add_argument('--checkpoint-every',type=int,default=0)
    p.add_argument('--resume',action='store_true')
    p.add_argument('--max-steps-this-run',type=int)
    p.add_argument('--lr',type=float)
    p.add_argument('--lr-min',type=float)
    a=p.parse_args()
    config=json.loads((ROOT/'config/base-100m.json').read_text())
    c=Config(**config['model'])
    trc=config['train']
    a.warmup=min(a.steps-1,max(1,round(.1*a.steps))) if a.warmup is None else a.warmup
    a.lr=trc['lr'] if a.lr is None else a.lr
    a.lr_min=trc['lr_min'] if a.lr_min is None else a.lr_min
    a.decay,a.clip=trc['weight_decay'],trc['clip']
    if (not 2<=a.seq<=c.context or not 0<=a.warmup<a.steps or not 0<a.lr_min<=a.lr
        or min(a.eval_windows,a.eval_batch,a.micro_batch,a.threads)<1
        or a.lam<0 or not math.isfinite(a.lam) or len(set(a.seeds))!=len(a.seeds)
        or not all(0<=seed<2**31 for seed in a.seeds) or a.checkpoint_every<0 or (a.max_steps_this_run is not None
        and (a.max_steps_this_run<1 or not a.checkpoint_every))):
        p.error('invalid experiment settings')
    if a.device.type not in ('cpu','cuda'):
        p.error('only CPU or CUDA explicitly supported')
    if a.device.type=='cuda':
        os.environ.setdefault('CUBLAS_WORKSPACE_CONFIG',':4096:8')
    torch.set_num_threads(a.threads)
    torch.set_float32_matmul_precision('highest')
    torch.use_deterministic_algorithms(True)
    train,valid,source=inputs(SimpleNamespace(data=a.data))
    ev=block_split(valid,a.seq,a.eval_windows)
    arms=ARMS+('entropy_detached',) if a.detached else ARMS
    protocol={'torch':str(torch.__version__),'device':str(a.device),'threads':a.threads,'steps':a.steps,
              'seq':a.seq,'warmup':a.warmup,'lr':a.lr,'lr_min':a.lr_min,'decay':a.decay,'clip':a.clip,
              'seeds':a.seeds,'arms':arms,'lambda':a.lam,'eval_windows':a.eval_windows,
              'micro_batch':a.micro_batch,'eval_batch':a.eval_batch,'calibration_tokens':1024,
              'batch_schedule':a.batch_schedule,'data_mode':source['mode'],'train_tokens_available':len(train),'valid_tokens_available':len(valid)}
    identity={'public_protocol':protocol,'data':source,'model_config':c.__dict__,
              'runner_version':1,'machine':platform.machine()}
    identity_blob=json.dumps(identity,sort_keys=True,allow_nan=False)
    a.signature=hashlib.sha256(identity_blob.encode()).hexdigest()
    if a.resume:
        require((a.out/'identity.json').read_text()==identity_blob,'resume settings or data mismatch')
    else:
        a.out.mkdir(parents=True,exist_ok=False)
        (a.out/'identity.json').write_text(identity_blob)
        atomic_json(a.out/'protocol.json',protocol)
    comp=[]
    for j,s in enumerate(a.seeds):
        # Rotated order to reduce confounding from wall-clock drift.
        order=arms[j%len(arms):]+arms[:j%len(arms)]
        metrics={}
        for n in order:
            logfile=a.out/f'{s}-{n}.json'
            if a.resume and logfile.exists():
                record=json.loads(logfile.read_text())
                if 'final' in record and len(record['steps'])==a.steps:
                    metrics[n]=record
                    continue
            try:
                metrics[n]=run_arm(a,c,train,ev,s,n,a.out)
            except Paused as exc:
                print(exc,flush=True)
                return
        e=metrics['entropy']['final']['nll']
        n=metrics['native']['final']['nll']
        g=metrics['gaussian']['final']['nll']
        comp.append({'seed':s,'entropy_minus_native_nll':e-n,'entropy_minus_gaussian_nll':e-g,
                     'ppl_ratio_to_native':math.exp(e-n),'ppl_ratio_to_gaussian':math.exp(e-g),
                     'point_gate': e-n<math.log(PPL_RATIO_GOAL) and e<g})
        atomic_json(a.out/'comparison.json',{'protocol':protocol,'paired':comp,
                    'note':'Exploratory paired seed estimates; three seeds do not establish generalization.'})
        print('paired',comp[-1],flush=True)


if __name__=='__main__':
    main()
