"""Three directed bridge checks; no model checkpoint or large-system timing."""
from argparse import ArgumentParser
from fractions import Fraction as F
from itertools import combinations, product
from pathlib import Path
import math
import numpy as np

from b2_two_cycle_certificate import b2_bounds
from ising_mh_report import exact_tau, write
from ising_mono_report import connected,proposal
from ising_plaquette import STATES,INDEX,ENERGY
from pca_attention_probe import evaluate


def gram_rows():
    rows=[]
    for n,a in product((4,16,64),(0.,1.,2.,4.)):
        sign=np.repeat([1.,-1.], n//2)
        # These are the scaled scores: rank-one symmetric Gram, equal row masses.
        G=a*np.outer(sign,sign)
        W=np.exp(G-G.max())
        Q=W/W.sum(axis=1,keepdims=True)
        pi=np.full(n,1/n)
        np.testing.assert_allclose(Q,Q.T,atol=1e-14)
        np.testing.assert_allclose(pi@Q,pi,atol=1e-14)
        tau=exact_tau(Q,pi,sign)
        expected=.5*math.exp(2*a)
        np.testing.assert_allclose(tau,expected,rtol=1e-10)
        uniform=np.tile(pi,(n,1))
        tau_uniform=exact_tau(uniform,pi,sign)
        np.testing.assert_allclose(tau_uniform,.5,atol=1e-13)
        rows.append(dict(indices=n,gram_strength=a,tau_gram_rows=tau,
                         tau_uniform_mh=tau_uniform,ratio=tau/tau_uniform))
    return rows


def gram_spins():
    rows=[]
    n=6
    S=tuple(product((-1,1),repeat=n)); Ix={s:i for i,s in enumerate(S)}
    for cross,beta in product((0.,.25),(0.35,.8,1.2)):
        # Explicit additional model: Gram entries are ferromagnetic couplings.
        # Not a Markov chain on row indices and not an implementation of attention.
        V=np.array([[1.,0.]]*3+[[cross,math.sqrt(1-cross*cross)]]*3)
        J=V@V.T
        edges=[(i,j,J[i,j]) for i,j in combinations(range(n),2) if J[i,j]>0]
        E=np.array([-sum(w*s[i]*s[j] for i,j,w in edges) for s in S])
        mag=np.array([abs(sum(s)) for s in S],dtype=float)
        pi=np.exp(-beta*(E-E.min()));pi/=pi.sum()
        local=np.zeros((len(S),len(S))); wolff=np.zeros_like(local)
        for i,s in enumerate(S):
            for k in range(n):
                j=Ix[s[:k]+(-s[k],)+s[k+1:]]
                local[i,j]=math.exp(min(0.,-beta*(E[j]-E[i])))/n
            local[i,i]=1.-local[i].sum()
            # Exact sum over active bonds and uniformly chosen seed.
            eligible=[(j,k,-math.expm1(-2*beta*w)) for j,k,w in edges if s[j]==s[k]]
            for bits in product((False,True),repeat=len(eligible)):
                prob=1/n
                components=[1<<k for k in range(n)]
                for (j,k,p),on in zip(eligible,bits):
                    prob*=p if on else 1-p
                    if on:
                        connected=components[j]|components[k]
                        for u in range(n):
                            if (connected>>u)&1: components[u]=connected
                for g in components:
                    j=Ix[tuple(-x if (g>>k)&1 else x for k,x in enumerate(s))]
                    wolff[i,j]+=prob
        for P in (local,wolff):
            B=pi[:,None]*P
            np.testing.assert_allclose(P.sum(1),1.,atol=1e-12)
            np.testing.assert_allclose(B,B.T,atol=1e-12)
            np.testing.assert_allclose(pi@P,pi,atol=1e-12)
        e0,e1=[exact_tau(P,pi,E) for P in (local,wolff)]
        m0,m1=[exact_tau(P,pi,mag) for P in (local,wolff)]
        rows.append(dict(sites=n,cross_block=cross,beta=beta,tau_energy_local=e0,
            tau_energy_wolff=e1,ratio_energy=e1/e0,tau_abs_m_local=m0,tau_abs_m_wolff=m1,
            ratio_abs_m=m1/m0))
    return rows


def diagnostic():
    # Keep X and G fixed while changing the value projection.
    X=np.eye(4); G=X@X.T
    train=np.vstack([np.diag([4.,3.,2.,1.]),-np.diag([4.,3.,2.,1.])])
    equal_values=np.ones((4,4))
    distinct_values=np.diag([1.,2.,3.,4.])
    rows=[]
    for kind,V in [('equal_channels',equal_values),('aligned_distinct',distinct_values)]:
        for mask_kind,S in [('unmasked',np.ones(G.shape,dtype=bool)),
                            ('one_key',np.eye(4,dtype=bool))]:
            assert np.array_equal(X@X.T,G)
            H,p0,p1,rel,_=evaluate(train,V,G,S,4,1.,.1)
            diag_before=p0@H;diag_after=p1@H
            for i in range(4):
                support=H[S[i]]
                span=float(np.max(support)-np.min(support))
                if span>1e-10: assert diag_after[i]<diag_before[i]
                else: np.testing.assert_allclose(diag_before[i],diag_after[i],atol=1e-14)
                rows.append(dict(value_projection=kind,mask=mask_kind,row=i,
                    entropy_span=span,diagnostic_before=diag_before[i],
                    diagnostic_after=diag_after[i],relative_original_output_delta=rel[i]))
    return rows


def certified_bisection():
    # z=(0,1) is the second row of G=I_2 (scaled scores, d=1).
    lo,hi=F(68,100),F(70)
    # g(t)=t-f(t); certify bracket signs with exact rationals.
    assert lo < b2_bounds(lo)[0] and b2_bounds(hi)[1] < hi
    rows=[]
    for i in range(37):
        mid=(lo+hi)/2
        fl,fu=b2_bounds(mid)
        residual=max(abs(mid-fl),abs(mid-fu))
        rows.append(dict(n=i,bisection_mid=float(mid),lo=float(lo),hi=float(hi),
            certified_abs_error=float(min((hi-lo)/2,residual)),
            raw_iteration_error_lower_bound=(0 if i==0 else
                float(max(F(0),lo-F(74,100))) if i%2 else float(max(F(0),F(19)-hi)))))
        if mid < fl:lo=mid
        elif mid>fu:hi=mid
        else: raise AssertionError('indeterminate sign at this precision')
    return rows


def monochromatic_counts(out):
    pools,edges=[],[]
    eligible={}
    Q4=proposal(4)
    for s,k,sigma in product(STATES,range(1,5),(-1,1)):
        g=[g for g in combinations(range(4),k)
           if connected(g) and all(s[j]==sigma for j in g)]
        key=(s,k,sigma);eligible[key]=g
        pools.append(dict(state=INDEX[s],spins=str(s),size=k,sign=sigma,count=len(g)))
    for (s,k,sigma),groups in eligible.items():
        for g in groups:
            t=tuple(-x if j in g else x for j,x in enumerate(s))
            reverse=eligible[(t,k,-sigma)]
            assert g in reverse
            a,b=len(groups),len(reverse)
            assert math.isclose(Q4[INDEX[t],INDEX[s]]/Q4[INDEX[s],INDEX[t]],a/b,rel_tol=1e-14)
            edges.append(dict(state=INDEX[s],reverse_state=INDEX[t],size=k,sign=sigma,
                group=str(g),count_direct=a,count_reverse=b,reverse_over_forward=a/b,
                equal_counts=a==b))
    write(out/'bridge_mono_pools.csv',pools)
    write(out/'bridge_mono_edges.csv',edges)
    rows=[]
    for cap,T,h in product((1,2,4),(1.5,2.),(-.25,.25)):
        Q=proposal(cap)
        E=np.asarray(ENERGY)-h*np.array([sum(s) for s in STATES])
        pi=np.exp(-(E-E.min())/T);pi/=pi.sum()
        flow=pi[:,None]*Q
        P=np.minimum(flow,flow.T)/pi[:,None]
        P+=np.diag(1-P.sum(axis=1))
        naive=Q*np.minimum(1,pi[None,:]/pi[:,None])
        naive+=np.diag(1-naive.sum(axis=1))
        res=float(abs(pi@P-pi).max());bare=float(abs(pi@naive-pi).max())
        assert res<1e-13 and bare>1e-6
        rows.append(dict(cap=cap,T=T,field=h,naive_error=bare,corrected_error=res))
    write(out/'bridge_mono_field_plaquette.csv',rows)
    print('mono pools',len(pools),'eligible edges',len(edges),'unequal pools',
          sum(not x['equal_counts'] for x in edges),'field tests',len(rows))


if __name__=='__main__':
    p=ArgumentParser(description=__doc__)
    p.add_argument('--out',type=Path,required=True)
    a=p.parse_args();a.out.mkdir(parents=True,exist_ok=True)
    monochromatic_counts(a.out)
    for name,fn in (
        ('bridge_gram_rows',gram_rows),('bridge_gram_wolff',gram_spins),
        ('bridge_gram_diagnostic',diagnostic),('bridge_b2_bisection',certified_bisection)):
        r=fn();write(a.out/(name+'.csv'),r);print(name,len(r))
