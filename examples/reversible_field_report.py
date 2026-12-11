"""Reversible tilting of zero-field Wolff, checked by enumeration and measured."""
from argparse import ArgumentParser
from pathlib import Path
from tempfile import TemporaryDirectory
from itertools import product
import math
import subprocess
import numpy as np

from ising_plaquette import ENERGY, STATES
from lego_exhaustive import wolff_kernel
from ising_mh_report import exact_tau, tau, write

FIELDS=(.02,.1,.25)
TEMPS=(2.,2.269)


def exact():
    rows=[]
    mag=np.array([sum(s) for s in STATES],dtype=float)
    for T,h in product(TEMPS,FIELDS):
        Q,pi=wolff_kernel(1/T,h)
        delta=(-h*mag[None,:])-(-h*mag[:,None])
        A=np.exp(np.minimum(0.,-delta/T))
        P=Q*A
        P+=np.diag(1-P.sum(axis=1))
        B=pi[:,None]*P
        err=float(abs(pi@P-pi).max())
        naive=float(abs(pi@Q-pi).max())
        db=float(abs(B-B.T).max())
        assert P.min()>-1e-14 and max(db,err)<1e-13 and naive>1e-5
        rows.append(dict(T=T,h=h,naive_stationarity_error=naive,
          corrected_stationarity_error=err,corrected_balance_error=db,
          tau_energy=exact_tau(P,pi,np.asarray(ENERGY)-h*mag),tau_m=exact_tau(P,pi,mag),
          accept_all_proposals=float(np.sum(pi[:,None]*Q*A))))
    return rows


def run(out,burn,keep):
    rows=[]
    with TemporaryDirectory() as d:
        d=Path(d)
        exe=d/'ising'; trace=d/'trace.bin'
        subprocess.run(['g++','-O3','-std=c++17',str(Path(__file__).with_name('ising_groups.cpp')),
                        '-o',str(exe)],check=True)
        for L,T,h in product((10,20),TEMPS,FIELDS):
            for meth,cap in [('local',1),('tilted_wolff',-1)]:
                for seed in range(5):
                    raw=subprocess.check_output([exe,str(L),str(T),str(cap),str(seed),
                                str(burn),str(keep),trace,str(h)],text=True)
                    per,moves,touched,_,secs=map(float,raw.split(','))
                    E0,M=np.fromfile(trace,dtype=np.int32).reshape(-1,2).T/(L*L)
                    E=E0-h*M
                    te,tm=tau(E),tau(M)
                    rows.append(dict(L=L,T=T,h=h,method=meth,seed=seed,
                        energy_per_spin=float(E.mean()),magnetization=float(M.mean()),
                        tau_energy=te,tau_magnetization=tm,
                        energy_efficiency_clock=keep/(2*te*secs) if te else None,
                        magnetization_efficiency_clock=keep/(2*tm*secs) if tm else None,
                        touched=touched/keep,seconds=secs,acceptance=moves/(keep*per)))
    write(out/'field_tilt_seeds.csv',rows)
    summary=[]
    for L,T,h in product((10,20),TEMPS,FIELDS):
        def med(m,k):
            a=[r[k] for r in rows if (r['L'],r['T'],r['h'],r['method'])==(L,T,h,m) and r[k] is not None]
            return float(np.median(a)) if a else math.nan
        summary.append(dict(L=L,T=T,h=h,
            energy_speedup=med('tilted_wolff','energy_efficiency_clock')/med('local','energy_efficiency_clock'),
            magnetization_speedup=med('tilted_wolff','magnetization_efficiency_clock')/med('local','magnetization_efficiency_clock'),
            energy_local=med('local','energy_per_spin'), energy_tilt=med('tilted_wolff','energy_per_spin'),
            magnetization_local=med('local','magnetization'),magnetization_tilt=med('tilted_wolff','magnetization'),
            acceptance_cluster=med('tilted_wolff','acceptance')))
    write(out/'field_tilt_summary.csv',summary)


if __name__=='__main__':
    p=ArgumentParser(description=__doc__)
    p.add_argument('--out',type=Path,required=True)
    p.add_argument('--exact-only',action='store_true')
    a=p.parse_args()
    a.out.mkdir(parents=True,exist_ok=True)
    write(a.out/'field_tilt_plaquette.csv',exact())
    if not a.exact_only: run(a.out,5000,20000)
