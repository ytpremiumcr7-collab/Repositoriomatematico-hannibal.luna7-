"""Generate a compact, data-free summary from completed pairs."""
from argparse import ArgumentParser
import json
from math import exp, sqrt, log
from pathlib import Path
from statistics import fmean, median, stdev


def read(path):
    return json.loads(path.read_text())


def summarize(path):
    protocol=read(path/'protocol.json')
    protocol.setdefault('batch_schedule','legacy-shift')
    rows=[]
    for seed in protocol['seeds']:
        arms={}
        for arm in protocol['arms']:
            f=read(path/f'{seed}-{arm}.json')
            if 'final' not in f or len(f['steps'])!=protocol['steps']:
                raise ValueError(f'incomplete campaign at {seed} {arm}')
            v=f['final']['nll']
            arms[arm]={'nll':v,'perplexity':exp(v),'initial_nll':f['initial']['nll'],
                       'train_tokens':sum(s['tokens'] for s in f['steps']),
                       'validation_tokens':f['final']['tokens'],
                       'median_grad_norm':median(s['grad_norm'] for s in f['steps']),
                       'median_step_s':median(s['seconds'] for s in f['steps'])}
        n,e,g=[arms[k]['nll'] for k in ('native','entropy','gaussian')]
        rows.append({'seed':seed,'arms':arms,
                     'audit':read(path/f'{seed}-native.json')['audit'],
                     'gaussian_calibration_sigma':read(path/f'{seed}-gaussian.json')['sigma_init_train'],
                     'entropy_minus_native_nll':e-n,'entropy_minus_gaussian_nll':e-g,
                     'passes_point_gate':(e-n<log(.995) and e<g)})
    stats={}
    for a in ('native','gaussian'):
        vals=[r[f'entropy_minus_{a}_nll'] for r in rows]
        m=fmean(vals)
        stats[a]={'mean_paired_nll_difference':m,
                  'relative_geometric_ppl_change_percent':100*(exp(m)-1.),
                  'paired_seed_nll_range':[min(vals),max(vals)]}
        if len(vals)==3 and protocol['batch_schedule']!='legacy-shift':
            # This interval treats the three seeded runs as independent draws
            # with approximately normal paired effects; it does NOT cover data-split variation.
            h=4.302652729749464*stdev(vals)/sqrt(3)
            stats[a]['exploratory_95_percent_t_interval_nll']=[m-h,m+h]
    return {'protocol':protocol,'runs':rows,'paired_summary':stats,
            'point_gate_log_ratio_native':log(.995),
            'note':'ppl ratio effect over seeds is geometric; pilot on fixed held-out windows, not a final test'}


if __name__=='__main__':
    ap=ArgumentParser(description=__doc__)
    ap.add_argument('directory',type=Path)
    a=ap.parse_args()
    print(json.dumps(summarize(a.directory),indent=2,allow_nan=False))
