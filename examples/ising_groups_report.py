"""Reproducible connected-cluster Metropolis report."""
from argparse import ArgumentParser
from itertools import combinations
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import numpy as np
from ising_plaquette import EDGES, ENERGY, INDEX, STATES, target
from ising_mh_report import TEMPS, exact_tau, tau, write

KS = (1, 4, 16, 64)


def connected(g):
    visited = {g[0]}
    for _ in g:
        for i, j in EDGES:
            if i in g and j in g and (i in visited or j in visited):
                visited.update((i, j))
    return len(visited) == len(g)


def exact():
    rows=[]
    for T in TEMPS:
        beta=1/T
        pi=np.array(target(beta))
        for cap in range(1,5):
            K=np.zeros((16,16))
            for k in range(1,cap+1):
                sets=[g for g in combinations(range(4),k) if connected(g)]
                for x,s in enumerate(STATES):
                    for g in sets:
                        y=INDEX[tuple(-v if i in g else v for i,v in enumerate(s))]
                        K[x,y]+=1/(cap*len(sets))
            np.testing.assert_allclose(K, K.T, atol=1e-14)
            p=K*np.minimum(1.,np.exp(-beta*(np.asarray(ENERGY)[None,:]-np.asarray(ENERGY)[:,None])))
            p+=np.diag(1-p.sum(axis=1))
            assert p.min() > -1e-14
            np.testing.assert_allclose(pi[:,None]*p,(pi[:,None]*p).T,atol=1e-14)
            np.testing.assert_allclose(pi@p,pi,atol=1e-14)
            rows.append(dict(T=T,Kmax=cap,stationarity_error=np.max(np.abs(pi@p-pi)),
                tau_energy_proposal=exact_tau(p,pi,ENERGY),
                tau_signed_m_proposal=exact_tau(p,pi,[sum(s) for s in STATES]),
                acceptance=pi@(1-np.diag(p))))
    return rows


def run(out,burn,keep):
    rows=[]
    with TemporaryDirectory() as tmp:
        root=Path(tmp)
        exe=root/'ising_groups'
        trace=root/'trace.bin'
        subprocess.run(['g++','-O3','-std=c++17',str(Path(__file__).with_name('ising_groups.cpp')),
                        '-o',str(exe)],check=True)
        for L in (10,20):
            for T in TEMPS:
                for K in KS:
                    for seed in range(5):
                        raw=subprocess.check_output([exe,str(L),str(T),str(K),str(seed),
                                                    str(burn),str(keep),trace],text=True)
                        per,moves,touched,accepted,secs=map(float,raw.split(','))
                        E,M=np.fromfile(trace,dtype=np.int32).reshape(-1,2).T/(L*L)
                        sign=np.sign(M[M!=0])
                        rows.append(dict(L=L,T=T,Kmax=K,seed=seed,energy=float(E.mean()),
                            abs_m=float(np.abs(M).mean()),
                            tau_energy=tau(E),tau_abs_m=tau(np.abs(M)),tau_signed_m=tau(M),
                            sign_crossings=np.count_nonzero(np.diff(sign)),seconds=secs,
                            proposals_per_record=per,touched_per_record=touched/keep,
                            acceptance=moves/(keep*per),accepted_spins_per_record=accepted/keep))
    write(out/'ising_group_seeds.csv',rows)
    summary=[]
    for L in (10,20):
        for T in TEMPS:
            for K in KS:
                subset=[r for r in rows if (r['L'],r['T'],r['Kmax'])==(L,T,K)]
                ref=[r for r in rows if (r['L'],r['T'],r['Kmax'])==(L,T,1)]
                def med(group,fn):
                    v=[x for r in group if (x:=fn(r)) is not None]
                    return float(np.median(v)) if v else None
                def ratio(fn):
                    a,b=med(subset,fn),med(ref,fn)
                    return a/b if a is not None and b else None
                te=lambda r: r['tau_energy']
                te_scaled=lambda r,key: r[key]*te(r) if te(r) is not None else None
                summary.append(dict(L=L,T=T,Kmax=K,
                    energy=np.mean([r['energy'] for r in subset]),
                    energy_seed_variance=np.var([r['energy'] for r in subset],ddof=1),
                    tau_energy_records=med(subset,te),
                    tau_ratio_records=ratio(te),
                    tau_ratio_proposals=ratio(lambda r:te_scaled(r,'proposals_per_record')),
                    tau_ratio_touched=ratio(lambda r:te_scaled(r,'touched_per_record')),
                    tau_ratio_clock=ratio(lambda r:te_scaled(r,'seconds')),
                    tau_abs_m_records=med(subset,lambda r:r['tau_abs_m']),
                    tau_signed_m_records=med(subset,lambda r:r['tau_signed_m']),
                    sign_crossings=sum(r['sign_crossings'] for r in subset),
                    acceptance=med(subset,lambda r:r['acceptance']),
                    seconds=med(subset,lambda r:r['seconds']),
                    tau_defined=sum(te(r) is not None for r in subset)))
    write(out/'ising_group_summary.csv',summary)


if __name__=='__main__':
    p=ArgumentParser(description=__doc__)
    p.add_argument('--out',type=Path,required=True)
    p.add_argument('--burn',type=int,default=5000)
    p.add_argument('--keep',type=int,default=20000)
    p.add_argument('--exact-only',action='store_true')
    a=p.parse_args()
    a.out.mkdir(parents=True,exist_ok=True)
    write(a.out/'ising_group_plaquette.csv',exact())
    if not a.exact_only: run(a.out,a.burn,a.keep)
