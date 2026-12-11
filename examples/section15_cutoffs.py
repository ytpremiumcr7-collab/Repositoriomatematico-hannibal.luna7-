"""Exact rational brackets for the Bernoulli nulls giving the 32/50 cutoff."""
from fractions import Fraction as F
from math import comb


def tail_ge(n, k, p):
    return sum((comb(n,j)*p**j*(1-p)**(n-j) for j in range(k,n+1)), F(0))


def cutoff(n, p, alpha):
    return next(k for k in range(n+2) if tail_ge(n,k,p)<=alpha)


def bracket(n,k,alpha,rounds=44):
    a,b=F(0),F(1)
    assert tail_ge(n,k,a)<alpha<tail_ge(n,k,b)
    for _ in range(rounds):
        mid=(a+b)/2
        prob=tail_ge(n,k,mid)
        if prob==alpha:return mid,mid
        if prob<alpha:a=mid
        else:b=mid
    assert tail_ge(n,k,a)<alpha<tail_ge(n,k,b)
    return a,b


if __name__=='__main__':
    alpha=F(1,20)
    for p,ref in [(F(1,2),32),(F(9,16),35),(F(9,17),33),(F(1665,3329),32)]:
        assert cutoff(50,p,alpha)==ref
    # Contrast A and B can disagree even with independent observations.
    assert tail_ge(50,32,F(1,2))<=alpha and tail_ge(0,0,F(1,2))==1
    assert tail_ge(50,30,F(1,2))>alpha and tail_ge(18,18,F(1,2))<=alpha
    # Exact counterexample to "the sentinel occurs only for p=1".
    assert F(99,100)**50 > alpha and cutoff(50,F(99,100),alpha)==51
    for k in (31,32):
        a,b=bracket(50,k,alpha)
        print(f'Tail{k}(p)=1/20: p in [{float(a):.12f}, {float(b):.12f}], '
              f'exact bounds {a}, {b}')
