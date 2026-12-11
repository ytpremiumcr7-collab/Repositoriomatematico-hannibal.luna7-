"""Exact state enumeration, floating-point evaluation; no sampling or fit."""
from collections import Counter
from itertools import product
from math import exp, fsum, isclose

STATES = tuple(product((-1, 1), repeat=4))
INDEX = {s: i for i, s in enumerate(STATES)}
EDGES = ((0, 1), (1, 3), (3, 2), (2, 0))
ENERGY = tuple(-sum(s[i] * s[j] for i, j in EDGES) for s in STATES)
TOL = 1e-12


def target(beta):
    m = min(beta * e for e in ENERGY)
    w = tuple(exp(m - beta * e) for e in ENERGY)
    z = fsum(w)
    return tuple(x / z for x in w)


def kernel(beta, heat_bath):
    k = [[0.] * len(STATES) for _ in STATES]
    for i, s in enumerate(STATES):
        for site in range(len(s)):
            t = s[:site] + (-s[site],) + s[site + 1:]
            j = INDEX[t]
            delta = beta * (ENERGY[j] - ENERGY[i])
            if heat_bath:
                a = exp(-abs(delta))
                accept = (a if delta >= 0 else 1.) / (1. + a)
            else:
                accept = exp(-max(0., delta))
            k[i][j] = accept / len(s)
        k[i][i] = 1. - fsum(k[i])
    return k


def check(beta):
    p = target(beta)
    assert isclose(fsum(p), 1., rel_tol=0, abs_tol=TOL)
    for kind in (False, True):
        k = kernel(beta, kind)
        assert all(min(row) >= -TOL and abs(fsum(row) - 1.) <= TOL for row in k)
        assert max(abs(p[i] * k[i][j] - p[j] * k[j][i])
                   for i in range(16) for j in range(16)) <= TOL
        assert max(abs(fsum(p[i] * k[i][j] for i in range(16)) - p[j])
                   for j in range(16)) <= TOL
    plus = exp(4 * beta)
    minus = exp(-4 * beta)
    mean = fsum(p[i] * ENERGY[i] for i in range(16))
    assert isclose(mean, 8. * (minus - plus) / (2. * (plus + minus) + 12.),
                   rel_tol=0, abs_tol=TOL)
    return mean


if __name__ == "__main__":
    spectrum = Counter(ENERGY)
    assert spectrum == {-4: 2, 0: 12, 4: 2}
    for beta in (0., 0.25, 0.7, 1., 2.):
        print(f"beta={beta:g}: Gibbs mean={check(beta):.10f}; balance + stationarity OK")
