"""Reproduce the exact plaquette and finite-run periodic Ising measurements."""
import argparse
import csv
from pathlib import Path
import subprocess
import tempfile
import numpy as np
from ising_plaquette import ENERGY, INDEX, STATES, target

METHODS = ('MH_uniforme', 'MH_campo_medio', 'Gibbs')
TEMPS = (1.0, 1.5, 2.0)


def field(beta, degree):
    if beta * degree <= 1:
        return 0.
    lo, hi = 0., 1.
    for _ in range(80):
        x = (lo + hi) / 2
        if np.tanh(beta * degree * x) > x:
            lo = x
        else:
            hi = x
    return min((lo + hi) / 2, 1 - 1e-12)


def transition(beta, method, m):
    p = np.zeros((16, 16))
    for i, s in enumerate(STATES):
        for k, old in enumerate(s):
            j = INDEX[s[:k] + (-old,) + s[k+1:]]
            q = (1 - m * old) / 2
            d = beta * (ENERGY[j] - ENERGY[i])
            if method == 'Gibbs':
                p[i, j] = 1 / (1 + np.exp(d)) / 4
            else:
                p[i, j] = min(q, np.exp(-d) * (1-q)) / 4
        p[i, i] = 1 - np.sum(p[i])
    return p


def exact_tau(p, pi, x):
    f = np.asarray(x) - np.dot(pi, x)
    g = np.linalg.solve(np.eye(len(p)) - p + np.tile(pi, (len(p), 1)), f)
    return float(np.dot(pi*f, g) / np.dot(pi*f, f) - .5)


def exact():
    rows = []
    for T in TEMPS:
        beta = 1/T
        pi = np.asarray(target(beta))
        for method in METHODS:
            m = field(beta, 2) if method == METHODS[1] else 0.
            p = transition(beta, method, m)
            balance = pi[:, None] * p
            err = float(np.max(np.abs(pi @ p - pi)))
            assert p.min() >= -1e-12
            assert np.max(np.abs(p.sum(axis=1)-1)) < 1e-12
            assert np.max(np.abs(balance-balance.T)) < 1e-12
            assert err < 1e-12
            rows.append(dict(T=T, method=method, m=m, mean_energy=float(pi@ENERGY),
                             tau_energy_proposal=exact_tau(p, pi, ENERGY),
                             tau_signed_m_proposal=exact_tau(p, pi, [sum(s) for s in STATES]),
                             stationary_error=err,
                             move_rate=float(pi @ (1 - np.diag(p)))))
    return rows


def tau(x):
    """Geyer initial positive/monotone paired sequence, tau=1/2+sum rho."""
    n = len(x)
    y = x - np.mean(x)
    fft = np.fft.rfft(y, 2*n)
    c = np.fft.irfft(fft * fft.conj(), 2*n)[:n]
    if c[0] == 0:
        return None
    q = (c[:n//2*2:2] + c[1:n//2*2:2]) / c[0]
    stop = np.flatnonzero(q <= 0)
    if len(stop):
        q = q[: stop[0]]
    return float(max(0., np.minimum.accumulate(q).sum() - .5))


def write(path, items):
    with path.open('w', newline='') as out:
        writer = csv.DictWriter(out, items[0].keys())
        writer.writeheader()
        writer.writerows(items)


def benchmark(out, burn, keep):
    rows = []
    block_means = {}
    with tempfile.TemporaryDirectory() as d:
        root = Path(d)
        src = Path(__file__).with_name('ising_mh_sweeps.cpp')
        exe = root / 'ising'
        trace = root / 'trace.bin'
        subprocess.run(['g++', '-std=c++17', '-O3', str(src), '-o', str(exe)], check=True)
        for L in (10, 20):
            for T in TEMPS:
                for mode, method in enumerate(METHODS):
                    for seed in range(5):
                        out_csv = subprocess.check_output(
                            [exe, str(L), str(T), str(mode), str(seed), str(burn), str(keep), trace],
                            text=True,
                        )
                        m, props, moves, seconds, total = map(float, out_csv.split(','))
                        x = np.fromfile(trace, dtype=np.int32).reshape(-1, 2) / (L*L)
                        e, signed = x.T
                        blocks = [float(np.mean(e[i:i+5000])) for i in range(0,len(e)-4999,5000)]
                        block_means[L,T,method,seed] = blocks
                        rows.append(dict(L=L,T=T,method=method,seed=seed,m=m,
                                         energy=float(e.mean()),abs_m=float(np.abs(signed).mean()),
                                         signed_m=float(signed.mean()),sign_crossings=int(
                                             np.count_nonzero(np.diff(np.sign(signed[signed != 0])))),
                                         tau_energy=tau(e),tau_abs_m=tau(np.abs(signed)),
                                         tau_signed_m=tau(signed),wall_seconds=seconds,
                                         wall_total=total,move_rate=moves/(keep*L*L),
                                         acceptance_given_change=moves/props if props else None))
        for row in rows:
            L,T,seed = (row[k] for k in ('L','T','seed'))
            # Replicates are independent; exclude the same seed even for the Gibbs row.
            ref = np.mean([r['energy'] for r in rows if r['L']==L and r['T']==T
                           and r['method']=='Gibbs' and r['seed']!=seed])
            blocks = block_means[L,T,row['method'],seed]
            matches = [abs(x-ref) <= .01*abs(ref) for x in blocks]
            row['first_3_blocks_in_1pct_sweep'] = next(
                (burn + 5000*(i+3) for i in range(len(matches)-2) if all(matches[i:i+3])), None
            )
        write(out/'ising_mh_seeds.csv',rows)
    summary=[]
    for L in (10,20):
        for T in TEMPS:
            group = [r for r in rows if (r['L'],r['T'])==(L,T)]
            ref=np.mean([r['energy'] for r in group if r['method']=='Gibbs'])
            tu=np.median([r['tau_energy'] for r in group if r['method']==METHODS[0]])
            for method in METHODS:
                a=[r for r in group if r['method']==method]
                stat = lambda k: [r[k] for r in a if r[k] is not None]
                med = lambda k: float(np.median(stat(k))) if stat(k) else None
                er=float(np.mean(stat('energy')))
                summary.append(dict(L=L,T=T,method=method,energy=er,
                  gibbs_reference=float(ref),relative_energy_error_gibbs=float(abs(er-ref)/abs(ref)),
                  energy_seed_variance=float(np.var(stat('energy'),ddof=1)),
                  abs_m=float(np.mean(stat('abs_m'))),tau_energy_sweeps=med('tau_energy'),
                  tau_over_uniform=med('tau_energy')/tu,
                  tau_abs_m_sweeps=med('tau_abs_m'),tau_signed_m_sweeps=med('tau_signed_m'),
                  sign_crossings_sum=sum(stat('sign_crossings')),
                  wall_median_seconds=med('wall_seconds'),move_rate=med('move_rate'),
                  acceptance_given_change=med('acceptance_given_change'),
                  within_1pct_3_blocks_n=len(stat('first_3_blocks_in_1pct_sweep')),
                  first_3_blocks_median_sweep=med('first_3_blocks_in_1pct_sweep')))
    write(out/'ising_mh_summary.csv',summary)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out', type=Path, required=True)
    parser.add_argument('--burn', type=int, default=10000)
    parser.add_argument('--keep', type=int, default=100000)
    parser.add_argument('--exact-only', action='store_true')
    args = parser.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    write(args.out/'ising_mh_plaquette.csv', exact())
    if not args.exact_only:
        benchmark(args.out, args.burn, args.keep)
