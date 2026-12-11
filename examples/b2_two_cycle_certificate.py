"""Exact rational endpoint bounds, not a floating-point trajectory.

Combines with the monotonicity of B2 for a nonpositive coefficient:
f([a,b]) = [f(b),f(a)] on a positive temperature interval.
"""
from fractions import Fraction as F
from math import factorial


def exp_neg_bounds(x):
    # Alternating terms decrease from order 1 onward for 0 <= x <= 2.
    assert 0 <= x <= 2
    lower=sum(((-x)**k/F(factorial(k)) for k in range(26)),F(0))
    upper=lower+x**25/F(factorial(25))
    assert 0 < lower <= upper <= 1
    return lower,upper


def log1p_bounds(y):
    assert 0 <= y <= 1
    r=y/(2+y)
    s=2*sum((r**(2*k+1)/F(2*k+1) for k in range(24)),F(0))
    return s,s+2*r**49/(49*(1-r*r))


def b2_bounds(t):
    x=1/t
    lo,hi=exp_neg_bounds(x)
    # log(1+q) and q/(1+q) increase in q.
    h_lo=log1p_bounds(lo)[0]+x*lo/(1+lo)
    h_hi=log1p_bounds(hi)[1]+x*hi/(1+hi)
    return 70-100*h_hi,70-100*h_lo


if __name__=='__main__':
    a,b,c,d=F(68,100),F(74,100),F(19),F(22)
    assert log1p_bounds(F(1))[1]<F(7,10)       # invariant lower T > 0
    f=lambda t: b2_bounds(t)
    assert a <= f(F(70))[0] <= f(F(70))[1] <= b
    assert c <= f(b)[0] and f(a)[1] <= d
    assert a <= f(d)[0] and f(c)[1] <= b
    assert b<c
    for t in (F(70),a,b,c,d):
        lo,hi=f(t)
        print(f'T={float(t):g}, f(T) ≈ {float((lo+hi)/2):.8f}')
    print('Exact rational bounds certify alternation between disjoint intervals.')
