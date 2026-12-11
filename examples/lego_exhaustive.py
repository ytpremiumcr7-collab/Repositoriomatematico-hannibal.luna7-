"""Finite exhaustive checks and bounded experiments for the two Lego interfaces."""
from argparse import ArgumentParser
from collections import Counter
from itertools import combinations, permutations, product
from pathlib import Path
import math
import subprocess
from tempfile import TemporaryDirectory

import numpy as np
from ising_plaquette import EDGES, ENERGY, INDEX, STATES, target
from ising_mh_report import exact_tau, tau, write
import strict_attention_k4 as attention

TEMPS=(1.,1.5,2.,2.269,2.5)


def attention_checks():
    count=0
    a0,z0=attention.A,attention.Z
    for z in ([0.]*4,[1000.,999.,-1000.,0.],[-5.,3.,2.,1.]):
        attention.Z=z
        for bits in product((False,True),repeat=4):
            for lam in (-2.,0.,1.,5.):
                h,p,y=attention.row(bits,lam,[1.,2.,3.,4.])
                assert np.isfinite(h+p+[y]).all()
                assert math.isclose(sum(p),float(any(bits)),abs_tol=1e-14)
                assert all(x==0 for x,b in zip(p,bits) if not b)
                for perm in permutations(range(4)):
                    attention.A=[[a[k]+shift for k in perm] for a,shift in zip(a0,[0.,3.,-4.,2.5])]
                    hp,pp,yp=attention.row(bits,lam,[1.,2.,3.,4.])
                    np.testing.assert_allclose(hp,h,atol=3e-14)
                    np.testing.assert_allclose(pp,p,atol=3e-14)
                    assert math.isclose(y,yp,abs_tol=3e-14)
                    attention.A=a0
                    count+=1
        attention.Z=z0
    return count


def cc(edges, root):
    out={root}
    for _ in range(4):
        for i,j in edges:
            if i in out or j in out: out.update((i,j))
    return out


def wolff_kernel(beta,h=0):
    # Candidate uses the zero-field bonds; h is a deliberate negative control
    # for the TARGET only, not part of the proposal.
    bond=-math.expm1(-2*beta)
    P=np.zeros((16,16))
    for i,s in enumerate(STATES):
        eligible=[(j,k) for j,k in EDGES if s[j]==s[k]]
        for bits in product((False,True),repeat=len(eligible)):
            activated=[edge for edge,yes in zip(eligible,bits) if yes]
            w=bond**len(activated)*(1-bond)**(len(bits)-len(activated))/4
            for root in range(4):
                grp=cc(activated,root)
                y=INDEX[tuple(-v if j in grp else v for j,v in enumerate(s))]
                P[i,y]+=w
    logp=-beta*(np.asarray(ENERGY)-h*np.asarray([sum(s) for s in STATES]))
    pi=np.exp(logp-logp.max());pi/=pi.sum()
    return P,pi


def exact_checks():
    # All 16 spin configurations, all subsets (including empty and global),
    # and three fields. The boundary expression must equal full recomputation.
    n=0
    for i,s in enumerate(STATES):
        for b in product((False,True),repeat=4):
            y=tuple(-x if yes else x for x,yes in zip(s,b))
            for h in (-.375,0.,.5):
                f=lambda x:-sum(x[j]*x[k] for j,k in EDGES)-h*sum(x)
                de=2*sum(s[j]*s[k] for j,k in EDGES if b[j]!=b[k])+2*h*sum(x for x,yes in zip(s,b) if yes)
                assert de==f(y)-f(s)
                n+=1
    res=[]
    for T in TEMPS:
        P,pi=wolff_kernel(1/T)
        B=pi[:,None]*P
        db=float(abs(B-B.T).max());stationary=float(abs(pi@P-pi).max())
        assert np.min(P)>=0
        assert np.max(abs(P.sum(axis=1)-1))<1e-13
        assert db<1e-13 and stationary<1e-13
        # Nonzero field breaks this specific zero-field algorithm.
        _,pih=wolff_kernel(1/T,.25)
        assert abs(pih@P-pih).max()>1e-5
        res.append(dict(T=T,balance_error=db,stationarity_error=stationary,
             field_negative_control=float(abs(pih@P-pih).max()),
             energy=float(pi@ENERGY),tau_energy=exact_tau(P,pi,ENERGY),
             tau_abs_m=exact_tau(P,pi,[abs(sum(s)) for s in STATES])))
    return n,res


def fixed_size_uniform_audit():
    # Rejection from the uniform law on k-subsets of the torus is exact if
    # completed. This caps the check; no claim that zero hits means impossible.
    rng=np.random.default_rng(67832)
    rows=[]
    for L in (10,20):
        n=L*L
        adj=[(r*L+(c+1)%L,r*L+(c-1)%L,((r+1)%L)*L+c,((r-1)%L)*L+c)
             for r in range(L) for c in range(L)]
        for k in (4,16,64):
            hits=0
            for _ in range(10000):
                group=set(rng.choice(n,k,replace=False).tolist())
                todo=[group.pop()]
                while todo:
                    i=todo.pop()
                    for j in adj[i]:
                        if j in group:
                            group.remove(j);todo.append(j)
                hits+=not group
            rows.append(dict(L=L,k=k,attempts=10000,connected_hits=hits))
    return rows


def anchored_uniform_check():
    L=4
    sites=range(L*L)
    adj=[(r*L+(c+1)%L,r*L+(c-1)%L,((r+1)%L)*L+c,((r-1)%L)*L+c)
         for r in range(L) for c in range(L)]
    anchors={(0,)}
    total=0
    for k in range(1,5):
        multiplicity=Counter()
        for r0 in sites:
            for g in anchors:
                image=tuple(sorted(((x//L+r0//L)%L)*L+(x%L+r0%L)%L for x in g))
                multiplicity[image]+=1
        # Independently enumerate all subsets. Do not reuse the anchor growth.
        connected_sets=set()
        for grp in combinations(sites,k):
            seen={grp[0]}
            for _ in grp:
                seen.update(j for i in tuple(seen) for j in adj[i] if j in grp)
            if len(seen)==k: connected_sets.add(grp)
        assert set(multiplicity)==connected_sets
        assert all(x==k for x in multiplicity.values())
        total+=len(connected_sets)
        anchors={tuple(sorted((*g,j))) for g in anchors for i in g for j in adj[i] if j not in g}
    return total


def modular_invariance_check():
    # Precompute the grid of centers/points and enumerate all tested radii.
    checks=0
    for q in range(1,65):
        a=np.arange(q)
        r=(a[:,None]-a[None,:])%q
        d=np.minimum(r,q-r)
        for radius in range(-1,q+2):
            expected=0 if radius<0 else min(q,2*radius+1)
            assert np.all((d<=radius).sum(axis=0)==expected)
            checks+=q
    return checks


def run(out,burn,keep):
    seeds=[]
    with TemporaryDirectory() as dir:
        root=Path(dir); exe=root/'ising'; trace=root/'trace.bin'
        subprocess.run(['g++','-O3','-std=c++17',str(Path(__file__).with_name('ising_groups.cpp')),
                        '-o',str(exe)],check=True)
        for L in (10,20):
            for T in TEMPS:
                for method,cap in [('single_flip',1),('Wolff',-1)]:
                    for seed in range(5):
                        result=subprocess.check_output([exe,str(L),str(T),str(cap),str(seed),
                                                       str(burn),str(keep),trace],text=True)
                        per,moves,touched,spinmoves,secs=map(float,result.split(','))
                        E,M=np.fromfile(trace,dtype=np.int32).reshape(-1,2).T/(L*L)
                        sign=np.sign(M[M!=0])
                        seeds.append(dict(L=L,T=T,method=method,seed=seed,
                            energy_per_spin=float(E.mean()),abs_m=float(np.abs(M).mean()),
                            tau_energy=tau(E),tau_abs_m=tau(np.abs(M)),
                            sign_crossings=int(np.count_nonzero(np.diff(sign))),
                            touched_per_record=touched/keep,proposals_per_record=per,seconds=secs,
                            effective_energy_per_second=keep/(2*tau(E)*secs) if tau(E) else None,
                            acceptance=moves/(per*keep)))
        exact_group_rows=[]
        for T in (1.,1.5,2.):
            for seed in range(5):
                raw=subprocess.check_output([exe,'10',str(T),'-2',str(seed),
                                             str(burn),str(keep),trace],text=True)
                per,moves,touched,spinmoves,secs=map(float,raw.split(','))
                E,M=np.fromfile(trace,dtype=np.int32).reshape(-1,2).T/100
                sign=np.sign(M[M!=0])
                local=next(r for r in seeds if (r['L'],r['T'],r['method'],r['seed'])==
                                               (10,T,'single_flip',seed))
                te=tau(E)
                exact_group_rows.append(dict(L=10,T=T,seed=seed,energy_per_spin=float(E.mean()),
                    tau_energy=te,sign_crossings=int(np.count_nonzero(np.diff(sign))),
                    seconds=secs,acceptance=moves/(per*keep),touched_per_record=touched/keep,
                    speedup_energy_clock=(keep/(2*te*secs)/local['effective_energy_per_second']
                                          if te and local['effective_energy_per_second'] else None)))
        write(out/'lego_uniform_k64_mixture.csv',exact_group_rows)
    write(out/'lego_wolff_seeds.csv',seeds)
    rows=[]
    for L,T in product([10,20],TEMPS):
        a,b=[[r for r in seeds if (r['L'],r['T'],r['method'])==(L,T,method)]
             for method in ['single_flip','Wolff']]
        med=lambda rs,k:np.median([r[k] for r in rs if r[k] is not None])
        rows.append(dict(L=L,T=T,energy_local=np.mean([r['energy_per_spin'] for r in a]),
            energy_wolff=np.mean([r['energy_per_spin'] for r in b]),
            tau_energy_local=med(a,'tau_energy'),tau_energy_wolff=med(b,'tau_energy'),
            speedup_energy_clock=med(b,'effective_energy_per_second')/med(a,'effective_energy_per_second'),
            sign_crossings_local=sum(r['sign_crossings'] for r in a),
            sign_crossings_wolff=sum(r['sign_crossings'] for r in b),
            seconds_local=med(a,'seconds'),seconds_wolff=med(b,'seconds'),
            touched_local=med(a,'touched_per_record'),touched_wolff=med(b,'touched_per_record')))
    write(out/'lego_wolff_summary.csv',rows)


if __name__=='__main__':
    p=ArgumentParser(description=__doc__)
    p.add_argument('--out',type=Path,required=True)
    p.add_argument('--exact-only',action='store_true')
    a=p.parse_args();a.out.mkdir(parents=True,exist_ok=True)
    print('attention finite cases:',attention_checks())
    print('connected subsets enumerated:',anchored_uniform_check())
    print('modular center/radius cases:',modular_invariance_check())
    n,rows=exact_checks()
    print('energy delta finite cases:',n)
    write(a.out/'lego_wolff_plaquette.csv',rows)
    write(a.out/'lego_uniform_rejection.csv',fixed_size_uniform_audit())
    if not a.exact_only: run(a.out,5000,20000)
