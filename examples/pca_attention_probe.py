"""A frozen-PCA §11-A probe. Without --input, only synthetic checks are run."""
from argparse import ArgumentParser
from pathlib import Path
import numpy as np


def fit(train, k):
    if train.ndim!=2 or k<1 or k>min(train.shape[0]-1,train.shape[1]):
        raise ValueError('need a training matrix and 1 <= K <= min(samples-1, d_value)')
    center=train.mean(axis=0)
    _, singular, vh=np.linalg.svd(train-center,full_matrices=False)
    scale=np.finfo(float).eps*max(train.shape)*singular[0]
    if singular[k-1]<=scale:
        raise ValueError('training data has numerical rank below K')
    # Fully specified sign convention for nonsingular principal directions.
    basis=vh[:k].copy()
    anchor=np.argmax(np.abs(basis),axis=1)
    basis*=np.where(basis[np.arange(k),anchor]<0,-1.,1.)[:,None]
    warning=bool(np.any(np.diff(singular[:min(k+1,len(singular))])**2<=scale**2))
    return center,basis,warning


def entropy(a):
    a=a-a.max(axis=-1,keepdims=True)
    w=np.exp(a)
    z=w.sum(axis=-1,keepdims=True)
    p=w/z
    return ((p*(np.log(z)-a)).sum(axis=-1))


def evaluate(train,V,z,mask,k=4,tau=1.,lam=.1,eps=1e-12):
    if not (np.isfinite(tau) and tau>0 and np.isfinite(lam)):
        raise ValueError('tau must be positive and lambda finite')
    if (z.ndim!=2 or V.ndim!=2 or train.ndim!=2 or V.shape[1]!=train.shape[1]
       or V.shape[0]!=z.shape[1] or mask.shape!=z.shape or mask.dtype!=bool):
        raise ValueError('expected train[M,d], values[N,d], logits[Q,N], mask[Q,N] (bool)')
    if not (np.all(np.isfinite(train)) and np.all(np.isfinite(V)) and np.all(np.isfinite(z[mask]))):
        raise ValueError('training, values and valid logits must be finite')
    center,basis,degenerate=fit(train,k)
    coords=((V-center)@basis.T)/tau
    if not np.all(np.isfinite(coords)): raise ValueError('unstable channel coordinates')
    H=entropy(coords)
    base,tilted=np.zeros_like(z,dtype=float),np.zeros_like(z,dtype=float)
    relative=np.zeros(len(z),dtype=float)
    for i,valid in enumerate(mask):
        if not np.any(valid): continue
        for dest,logits in ((base,z[i,valid]),(tilted,z[i,valid]-lam*H[valid])):
            w=np.exp(logits-np.max(logits)); dest[i,valid]=w/w.sum()
        delta=(tilted[i,valid]-base[i,valid])@V[valid]
        scale=np.sqrt(np.mean(np.sum(V[valid]**2,axis=-1)))
        relative[i]=np.linalg.norm(delta)/max(eps,scale)
    return H,base,tilted,relative,degenerate


def synthetic():
    rng=np.random.default_rng(224)
    train=rng.normal(size=(256,6))*np.arange(1,7)
    V=rng.normal(size=(9,6))
    z=rng.normal(size=(3,9))
    mask=np.array([[1]*9,[1,1,1,0,0,0,0,0,0],[0]*9],dtype=bool)
    h,p0,p,rel,tie=evaluate(train,V,z,mask)
    assert not tie and np.all(p[~mask]==0)
    assert np.max(rel)>1e-6 and rel[2]==0.
    assert np.array_equal(*evaluate(train,V,z,mask,k=1)[1:3])
    assert np.array_equal(*evaluate(train,V,z,mask,lam=0)[1:3])
    oriented=np.array([[2.,0.,0.,0.]])
    reversed=oriented*np.array([-1,1,1,1])
    h1,h2=entropy(oriented)[0],entropy(reversed)[0]
    assert abs(h1-h2)>.2
    print('Synthetic checks only. Relative output changes:',rel.tolist())
    print('Reversing one PC can change signed channel entropy:',h1,h2)


if __name__=='__main__':
    p=ArgumentParser(description=__doc__)
    p.add_argument('--input',type=Path)
    p.add_argument('--k',type=int,default=4)
    p.add_argument('--tau',type=float,default=1.)
    p.add_argument('--lam',type=float,default=.1)
    a=p.parse_args()
    if not a.input:
        synthetic()
    else:
        with np.load(a.input,allow_pickle=False) as d:
            h,p0,p1,rel,tie=evaluate(*(d[k] for k in ('train','values','logits','mask')),a.k,a.tau,a.lam)
        print('per-row relative output changes:',rel.tolist(),'; near ties in PCA:',tie)
