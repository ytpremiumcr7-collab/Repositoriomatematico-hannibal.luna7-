"""State-dependent monochromatic sets: exact pools, counts, and Hastings."""
from argparse import ArgumentParser
from itertools import combinations,product
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
import numpy as np
from ising_plaquette import INDEX,ENERGY,STATES,target
from ising_groups_report import connected
from ising_mh_report import exact_tau,tau,write


def proposal(cap):
    P=np.zeros((16,16))
    by_size={k:[g for g in combinations(range(4),k) if connected(g)] for k in range(1,cap+1)}
    for i,s in enumerate(STATES):
        for k,sigma in product(range(1,cap+1),(-1,1)):
            label=1/(cap*2)
            admissible=[g for g in by_size[k] if all(s[v]==sigma for v in g)]
            if not admissible: P[i,i]+=label
            for g in admissible:
                j=INDEX[tuple(-x if v in g else x for v,x in enumerate(s))]
                P[i,j]+=label/len(admissible)
    np.testing.assert_allclose(P.sum(axis=1),1.,rtol=0,atol=1e-14)
    assert np.array_equal(P>0,P.T>0)
    return P


def exact():
    result=[]
    for cap,T in product((1,2,3,4),(1.,1.5,2.,2.269)):
        Q=proposal(cap)
        pi=np.asarray(target(1/T))
        flux=pi[:,None]*Q
        p=np.minimum(flux,flux.T)/pi[:,None]
        p+=np.diag(1-p.sum(axis=1))
        wrong=Q*np.minimum(1.,pi[None,:]/pi[:,None])
        wrong+=np.diag(1-wrong.sum(axis=1))
        err=float(abs(pi@p-pi).max())
        bal=float(abs(pi[:,None]*p-(pi[:,None]*p).T).max())
        bad=float(abs(pi@wrong-pi).max())
        assert err<1e-13 and bal<1e-13 and bad>1e-6
        result.append(dict(T=T,cap=cap,proposal_asymmetry=float(abs(Q-Q.T).max()),
                           naive_stationary_error=bad,corrected_stationary_error=err,
                           corrected_balance_error=bal,tau_energy_proposal=exact_tau(p,pi,ENERGY)))
    return result


def run(out,burn,keep):
    rows=[]
    with TemporaryDirectory() as d:
        d=Path(d); exe=d/'ising';trace=d/'trace.bin'
        subprocess.run(['g++','-O3','-std=c++17',str(Path(__file__).with_name('ising_mono_groups.cpp')),
                        '-o',str(exe)],check=True)
        for L,T,cap,seed in product((10,20),(1.,1.5,2.),(0,4),range(5)):
            raw=subprocess.check_output([exe,str(L),str(T),str(cap),str(seed),
                                         str(burn),str(keep),trace],text=True)
            attempted,empty,touched,accepted,secs=map(float,raw.split(','))
            E,M=np.fromfile(trace,dtype=np.int32).reshape(-1,2).T/(L*L)
            te=tau(E)
            sign=np.sign(M[M!=0])
            rows.append(dict(L=L,T=T,cap=cap,seed=seed,energy=float(E.mean()),tau_energy=te,
                sign_crossings=np.count_nonzero(np.diff(sign)),seconds=secs,
                tau_touch_work=te*touched/keep if te is not None else None,
                energy_per_second=keep/(2*te*secs) if te else None,
                acceptance_per_attempt=accepted/attempted,empty_fraction=empty/attempted,
                acceptance_given_offer=accepted/(attempted-empty)))
    write(out/'ising_mono_seeds.csv',rows)
    summary=[]
    for L,T in product((10,20),(1.,1.5,2.)):
        local,mono=[[r for r in rows if (r['L'],r['T'],r['cap'])==(L,T,cap)] for cap in (0,4)]
        med=lambda x,k:np.median([r[k] for r in x if r[k] is not None])
        summary.append(dict(L=L,T=T,energy_local=np.mean([r['energy'] for r in local]),
            energy_mono=np.mean([r['energy'] for r in mono]),tau_local=med(local,'tau_energy'),
            tau_mono=med(mono,'tau_energy'),work_ratio=med(mono,'tau_touch_work')/med(local,'tau_touch_work'),
            clock_speedup=med(mono,'energy_per_second')/med(local,'energy_per_second'),
            sign_crossings_local=sum(r['sign_crossings'] for r in local),
            sign_crossings_mono=sum(r['sign_crossings'] for r in mono),
            acceptance_mono=med(mono,'acceptance_per_attempt'),empty_mono=med(mono,'empty_fraction'),
            seconds_local=med(local,'seconds'),seconds_mono=med(mono,'seconds')))
    write(out/'ising_mono_summary.csv',summary)


if __name__=='__main__':
    p=ArgumentParser(description=__doc__)
    p.add_argument('--out',required=True,type=Path)
    p.add_argument('--exact-only',action='store_true')
    p.add_argument('--burn',default=3000,type=int)
    p.add_argument('--keep',default=12000,type=int)
    a=p.parse_args()
    a.out.mkdir(parents=True,exist_ok=True)
    write(a.out/'ising_mono_plaquette.csv',exact())
    if not a.exact_only:run(a.out,a.burn,a.keep)
