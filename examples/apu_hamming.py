"""Importable binary candidate generator for comparable APU cost vectors."""
from math import acos, comb, fsum, pi
import numpy as np


def fit_pca(train, bits=256):
    """Fit on comparable training vectors only; freeze center and projection."""
    x = np.asarray(train, dtype=np.float64)
    if x.ndim != 2 or not isinstance(bits, int) or bits < 1 or not np.isfinite(x).all():
        raise ValueError("expected finite training matrix and positive bit count")
    if bits > min(x.shape[1], x.shape[0]-1):
        raise ValueError("not enough features or centered observations for PCA")
    if (x < 0).any():
        raise ValueError("APU cost contributions must be nonnegative")
    mu = x.mean(axis=0)
    centered = x-mu
    if not np.isfinite(centered).all():
        raise ValueError("rescale overflowing training costs in common units")
    _, s, vt = np.linalg.svd(centered, full_matrices=False)
    if s[bits-1] <= s[0]*max(x.shape)*np.finfo(float).eps:
        raise ValueError("not enough numerically independent PCA directions")
    w = vt[:bits].T.copy()
    order = np.argmax(np.abs(w), axis=0)
    w *= np.where(w[order,np.arange(bits)] < 0, -1., 1.)
    return mu,w


def descriptor(cost, mu, w):
    """Raw bit vector. Ties are 1; an all-zero projection is unavailable."""
    x,mu,w = [np.asarray(a,dtype=np.float64) for a in (cost,mu,w)]
    if (x.ndim != 1 or mu.shape != x.shape or w.ndim != 2 or
            w.shape[0] != len(x) or not w.shape[1] or
            not all(np.isfinite(a).all() for a in (x,mu,w)) or (x < 0).any()):
        raise ValueError("incompatible, nonfinite or negative APU input")
    scores = (x-mu) @ w
    if not np.isfinite(scores).all() or not np.any(scores != 0):
        raise ValueError("unavailable projection")
    return tuple(int(v >= 0.) for v in scores)


def pack_words(bits):
    """Bit i belongs to bit i%32 of unsigned word i//32."""
    bits = tuple(bits)
    if not bits or any(b != 0 and b != 1 for b in bits):
        raise ValueError("expected bits, not signed values")
    return tuple(sum(int(b) << j for j,b in enumerate(bits[i:i+32]))
                 for i in range(0,len(bits),32))


def hamming(x,y,nbits):
    """Count valid bits only; mask high padding in the final uint32."""
    size = (nbits+31)//32
    if nbits < 1 or len(x) != size or len(y) != size:
        raise ValueError("word length mismatch")
    if any(not isinstance(w,(int,np.integer)) or not 0 <= w < 2**32 for w in (*x,*y)):
        raise ValueError("expected uint32 words")
    return sum(((int(a)^int(b)) & ((1<<min(32,nbits-32*i))-1)).bit_count()
               for i,(a,b) in enumerate(zip(x,y)))


def strict_tail(p, nbits=256, threshold=64):
    """Independent Bernoulli bits only; P(distance strictly below threshold)."""
    if not 0 <= p <= 1 or nbits < 1:
        raise ValueError("invalid binomial model")
    return fsum(comb(nbits,k)*p**k*(1-p)**(nbits-k)
                for k in range(max(0,min(nbits+1,threshold))))


def _checks():
    from random import Random

    def require(ok):
        if not ok:
            raise AssertionError("APU/Hamming regression failed")

    def reject(call):
        try:
            call()
        except ValueError:
            return
        raise AssertionError("invalid input accepted")

    rng=Random(348)
    exact = tuple(pack_words(((m>>j)&1 for j in range(8))) for m in range(256))
    for a in range(256):
        for b in range(256):
            require(hamming(exact[a],exact[b],8)==sum((a>>j&1)!=(b>>j&1) for j in range(8)))
    z=pack_words([0]*256)
    for i in range(256):
        bits=[0]*256
        bits[i]=1
        words=pack_words(bits)
        require(len(words)==8 and words[i//32]==1<<(i%32) and hamming(z,words,256)==1)
    for n in (1,7,31,32,33,63,64,65,255,256,257):
        x,y,w=[[rng.randrange(2) for _ in range(n)] for _ in range(3)]
        a,b,c=map(pack_words,(x,y,w))
        d=hamming(a,b,n)
        require(d==hamming(b,a,n)==sum(i!=j for i,j in zip(x,y)))
        require(d<=hamming(a,c,n)+hamming(c,b,n))
        require(hamming(a,a,n)==0 and hamming(a,pack_words([1-i for i in x]),n)==n)
    require(hamming((0,0), (0,0xFFFFFFFE),33)==0)
    for k in (63,64,65):
        x=pack_words([1]*k+[0]*(256-k))
        require((hamming(z,x,256)<64)==(k==63))
    reject(lambda: pack_words([-1,1]))
    reject(lambda: hamming((2**32,),(0,),32))
    reject(lambda: fit_pca([[0,1],[0,2]],2))
    reject(lambda: fit_pca([[0,0],[1,1],[2,2]],2))
    reject(lambda: descriptor([1,1],[1,1],np.eye(2)))
    reject(lambda: descriptor([1,float('nan')],[0,0],np.eye(2)))

    training=np.array([[6.,3.],[0.,3.],[3.,5.],[3.,1.]])
    mu,wfit=fit_pca(training,2)
    mu_shift,w_shift=fit_pca(training+10.,2)
    require(np.allclose(mu,[3.,3.]) and np.allclose(wfit,np.eye(2)))
    require(descriptor(training[0],mu,wfit)==descriptor(training[0]+10.,mu_shift,w_shift))
    x=np.array([1.,2.])
    require(descriptor([1,0],[0,0],np.eye(2))==(1,1))  # documented tie
    require(descriptor(x,[0,0],np.eye(2))==descriptor(100*x,[0,0],np.eye(2)))
    require(hamming(pack_words(descriptor([1,2],[2,1],np.eye(2))),
                    pack_words(descriptor([3,4],[2,1],np.eye(2))),2)==1)
    require(abs(acos(1/np.sqrt(2))/pi-.25)<1e-15)
    require(abs(strict_tail(.5)-sum(comb(256,k) for k in range(64))/2**256)<1e-28)
    require(abs(strict_tail(.25)-.47602179096593805)<2e-14)

    # Independent Gaussian projections: test angular calibration, not PCA.
    nrng=np.random.default_rng(348)
    w=nrng.normal(size=(2,256*128))
    for angle in (0.,pi/6,pi/4,pi/2,pi):
        b=np.array([np.cos(angle),np.sin(angle)])
        actual=np.mean((w[0]>=0)!=(b@w>=0))
        require(abs(actual-angle/pi)<.012)
    print(f'APU: 65,536 exhaustivas (8 bits), 256 posiciones, padding, umbral y PCA; '
          f'P(d<64 | p=.5)={strict_tail(.5):.8g}, P(d<64 | p=.25)={strict_tail(.25):.8g}')


def native_check():
    """Independent Python/C++17 result comparison using the packed interface."""
    from pathlib import Path
    from random import Random
    from subprocess import run
    from tempfile import TemporaryDirectory

    rng=Random(348)
    x=tuple([0]*8)
    vectors=[(x,pack_words([1 if i==j else 0 for i in range(256)])) for j in range(256)]
    vectors += [(x,pack_words([1]*k+[0]*(256-k))) for k in (0,63,64,65,256)]
    vectors += [(tuple(rng.getrandbits(32) for _ in range(8)),
                 tuple(rng.getrandbits(32) for _ in range(8))) for _ in range(1024)]
    data=''.join(' '.join(format(w,'08x') for w in a+b)+'\n' for a,b in vectors)
    src=Path(__file__).with_name('apu_hamming_popcount.cpp')
    with TemporaryDirectory() as tmp:
        binary=Path(tmp)/'apu-distance'
        run(['g++','-std=c++17','-O3','-Wall','-Wextra','-Wpedantic','-Werror',src,'-o',binary],check=True)
        got=run([binary],input=data,text=True,capture_output=True,check=True)
        if list(map(int,got.stdout.split())) != [hamming(a,b,256) for a,b in vectors]:
            raise AssertionError("C++ and Python descriptors disagreed")
    print(f'APU C++/Python: {len(vectors)} exact packed comparisons')


if __name__ == '__main__':
    from argparse import ArgumentParser
    p=ArgumentParser(description=__doc__)
    p.add_argument('--native',action='store_true')
    a=p.parse_args()
    _checks()
    if a.native:
        native_check()
