"""Deterministic real-arithmetic checks for a causal per-key tilt."""
from itertools import product
from math import exp, expm1, fsum, isclose, log, tanh
from random import Random


def softmax(logits):
    if not logits:
        return []
    c=max(logits)
    w=[exp(x-c) for x in logits]
    a=fsum(w)
    return [x/a for x in w]


def tilt(scores, h, lam):
    if not scores:
        return [],[]
    c=max(scores)
    x=[v-c for v in scores]
    return softmax(x),softmax([z-lam*e for z,e in zip(x,h)])


def check(value,label):
    if not value:
        raise AssertionError(label)


def run():
    rng=Random(614)
    count=0
    for b,n,lam in product(range(60),range(1,9),(.01,.1,.5,1.)):
        z=[rng.uniform(-8,8) for _ in range(n)]
        h=[rng.uniform(0,log(4)) for _ in range(n)]
        v=[rng.uniform(-2,2) for _ in range(n)]
        p,q=tilt(z,h,lam)
        d=max(h)-min(h)
        mean=fsum(a*e for a,e in zip(p,h))
        var=fsum(a*(e-mean)**2 for a,e in zip(p,h))
        r=fsum((a-bb)*(e-mean) for a,bb,e in zip(p,q,h))
        tv=.5*fsum(abs(a-bb) for a,bb in zip(p,q))
        lo=0 if d==0 else var*(-expm1(-lam*d))/d
        hi=0 if d==0 else var*expm1(lam*d)/d
        check(lo-2e-15<=r<=hi+2e-15,'entropy witness envelope')
        check(tv<=tanh(lam*d/4)+2e-15,'total variation envelope')
        check(abs(fsum((a-bb)*x for a,bb,x in zip(p,q,v)))<=tv*(max(v)-min(v))+2e-15,
              'value diameter envelope')
        j=fsum((a-bb)*log(a/bb) for a,bb in zip(p,q))
        check(isclose(j,lam*r,rel_tol=1e-7,abs_tol=2e-15),'symmetric KL')
        check((tv==0)==(n==1),'single-key null case')
        count+=1
    z=[float(2**53)]*2
    h=[log(4),.9182837654579437]
    check(softmax([a-.1*b for a,b in zip(z,h)])==[.5,.5],'rounded false null fixture')
    check(tilt(z,h,.1)==tilt([0.,0.],h,.1) and tilt(z,h,.1)[1][0] != .5,'center before bias')
    # Column reweighting of one fixed channel law is not a feedback mechanism.
    q=[.125,.375,.5]
    for mass in (.25,1.,2.):
        scaled=[mass*x for x in q]
        got=[x/fsum(scaled) for x in scaled]
        check(got==q,'normalized same-key feedback is constant')
    check([fsum(range(i+1))/(i+1) for i in (0,3,7)]==[0,1.5,3.5],'causal absolute positions')
    # A flat head output can mask changed distributions.
    p,q=tilt([0.]*4,[1.3,1.3,.9,.9],.5)
    check(p!=q and isclose(fsum(p[1::2]),fsum(q[1::2]),abs_tol=1e-15),'readout cancellation')
    # Positive temperature feedback is reinforcing, not flattening recovery.
    def temperature_entropy(t):
        p=softmax([0.,1./t])
        return -fsum(x*log(x) for x in p)
    hstep=1e-5
    p=softmax([0.,1.])
    slope=(temperature_entropy(1.+hstep)-temperature_entropy(1.-hstep))/(2*hstep)
    check(isclose(slope,p[0]*p[1],rel_tol=1e-8),'temperature slope variance')
    # Two changed heads can cancel exactly under a linear output projection.
    d0,d1=.5,-.5
    check(d0 != 0 and d1 != 0 and d0+d1==0,'head readouts need not add in magnitude')
    print(f'Cero §11-A: {count} rowwise envelopes plus causal, numerical and cancellation controls')


if __name__=='__main__':
    run()
