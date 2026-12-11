"""Four fixed auxiliary channels; no dependence on values or feedback."""
from math import exp, log, fsum, isclose

A = [[0.,0.,0.,0.], [0.,0.,0.,0.],
     [log(3),0.,0.,0.], [log(3),0.,0.,0.]]
Z = [0.]*4


def softmax_masked(z, valid):
    if not any(valid):
        return [0.]*len(z)
    peak = max(x for x, keep in zip(z, valid) if keep)
    w = [exp(x-peak) if keep else 0. for x,keep in zip(z, valid)]
    total = fsum(w)
    return [x/total for x in w]


def row(valid, lam, values):
    q = [softmax_masked(a,[True]*4) if keep else [0.]*4 for a,keep in zip(A,valid)]
    h = [-fsum(x*log(x) for x in qr if x>0) for qr in q]
    p = softmax_masked([z-lam*hj for z,hj in zip(Z,h)],valid)
    return h,p,fsum(pj*v for pj,v in zip(p,values))


if __name__=='__main__':
    cases = [
        ('changed_distribution_same_output',[True]*4,[0.,1.,0.,1.]),
        ('changed_distribution_changed_output',[True,False,True,False],[0.,999.,1.,999.]),
        ('no_valid_keys',[False]*4,[1.,2.,3.,4.]),
        ('one_valid_key',[False,True,False,False],[1.,2.,3.,4.]),
        ('equal_entropy_on_support',[True,True,False,False],[1.,2.,3.,4.]),
    ]
    for name,valid,v in cases:
        h,p0,y0=row(valid,0.,v)
        _,p,y=row(valid,1.,v)
        assert all(pj==0 for pj,b in zip(p,valid) if not b)
        assert isclose(fsum(p),float(any(valid)),abs_tol=1e-12)
        assert (p!=p0) == name.startswith('changed_distribution')
        assert (not isclose(y,y0,abs_tol=1e-12)) == name.endswith('changed_output')
        print(f'{name}: H={h}, P0={p0}, P1={p}, y0={y0:.9f}, y1={y:.9f}')
