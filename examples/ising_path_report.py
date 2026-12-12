"""Exact checks and an opt-in matched-clock Ising screen."""
from argparse import ArgumentParser
from collections import defaultdict
import csv
from fractions import Fraction as F
from pathlib import Path
from random import Random
import subprocess
from tempfile import TemporaryDirectory


def exact():
    sites = tuple(range(4))

    def spin(s, i):
        return (s >> i) & 1

    def frontier(s, order):
        return [i for i in sites if i not in order
                and any((i-j) % 4 in (1, 3) for j in order)
                and spin(s, i) == spin(s, order[0])]

    def paths(s, order, k, q=F(1)):
        if len(order) == k:
            yield order, q
        else:
            options = frontier(s, order)
            for j in options:
                yield from paths(s, order+(j,), k, q/len(options))

    for h in (0, 1):
        w = [2**sum((spin(s, i) == spin(s, (i+1) % 4)) + h*spin(s, i)
                    for i in sites) for s in range(16)]
        pi = [F(x, sum(w)) for x in w]
        flows = {b:[[F(0) for _ in pi] for _ in pi] for b in (True, False)}
        completed = asymmetric = 0
        raw = [[F(0) for _ in pi] for _ in pi]
        for s in range(16):
            for r in sites:
                for k in (1, 2, 3, 4):
                    for order, q in paths(s, (r,), k):
                        t = s ^ sum(1<<i for i in order)
                        qrev = F(1)
                        for j in range(1, k):
                            options = frontier(t, order[:j])
                            assert order[j] in options
                            qrev /= len(options)
                        completed += 1
                        asymmetric += q != qrev
                        raw[s][t] += q/16
                        for corrected, matrix in flows.items():
                            matrix[s][t] += min(pi[s]*q, pi[t]*(qrev if corrected else q))/16
        assert (completed, asymmetric) == (224, 128)
        for corrected, matrix in flows.items():
            for s in range(16):
                matrix[s][s] = pi[s] - sum(matrix[s])
                assert matrix[s][s] >= 0
            deviation = max(abs(sum(row[j] for row in matrix)-pi[j]) for j in range(16))
            if corrected:
                assert all(matrix[i][j] == matrix[j][i] for i in range(16) for j in range(16))
                assert deviation == 0
                if h == 0:
                    s,t=1,7
                    assert matrix[s][t]/pi[s] == F(1,16)
                    assert min(pi[s]*raw[s][t], pi[t]*raw[t][s])/pi[s] == F(3,32)
            else:
                assert deviation == (F(3,82) if h == 0 else F(1,42))
        print(f'Ising cycle h={h}: exact balance; 128/224 asymmetric paths, omission fails')


def benchmark(path, budget):
    import numpy as np

    def ess(x):
        x = np.asarray(x, float)
        y = x-x.mean()
        if not np.any(y):
            return 0.
        n = len(y)
        f = np.fft.rfft(y, 1 << (2*n-1).bit_length())
        ac = np.fft.irfft(f*f.conj())[:n]
        rho = ac/ac[0]
        old = float('inf')
        total = 0.
        for g in rho[:2*(n//2)].reshape(-1,2).sum(axis=1):
            if g <= 0.:
                break
            old = min(old,g)
            total += old
        return n/max(1., 2*total-1.)

    src = Path(__file__).with_name('ising_path_growth.cpp')
    with TemporaryDirectory() as td:
        binary,trace = Path(td)/'ising',Path(td)/'trace.csv'
        subprocess.run(['g++','-std=c++17','-O3','-Wall','-Wextra','-Wpedantic','-Werror',str(src),'-o',str(binary)], check=True)

        def run(l,t,h,arm,seed,burn,seconds,check=False):
            args = [binary,l,t,h,arm,seed,burn,seconds,trace]
            if check:
                args.append('check')
            counters = [int(x) for x in subprocess.check_output(list(map(str,args)),text=True).strip().split(',')]
            data = np.loadtxt(trace,delimiter=',',skiprows=1,ndmin=2)
            return counters, data

        a,x=run(10,2.,.25,'local',39,50,.02,True)
        b,y=run(10,2.,.25,'path1',39,50,.02,True)
        overlap = min(len(x),len(y))
        assert overlap >= 10 and np.array_equal(x[:overlap,1:],y[:overlap,1:])
        run(10,2.,.25,'path8',39,50,.02,True)
        runs=[(l,t,h,seed,arm) for l in (10,20) for t,h in ((2.,0.),(2.2,0.),(2.,.25))
              for seed in (39,40,41,42,43) for arm in ('local','path4','path8','wolff')]
        Random(42).shuffle(runs)
        data=[]
        for l,t,h,seed,arm in runs:
            (attempt,complete,accepted,spins,work),trace_data=run(l,t,h,arm,seed,1000,budget)
            elapsed=float(trace_data[-1,0])
            M=trace_data[:,2]
            E=trace_data[:,1]-h*M
            nonzero=M[M!=0]
            data.append(dict(L=l,T=t,h=h,seed=seed,arm=arm,seconds=elapsed,n=len(E),attempts=attempt,
                             complete=complete,accepted=accepted,touched=spins,frontier_work=work,
                             acc_complete=accepted/max(1,complete),dead=1-complete/attempt,
                             energy_per_site=float(E.mean()/l**2),Mabs_per_site=float(abs(M).mean()/l**2),
                             energy_ess_s=ess(E)/elapsed,absM_ess_s=ess(abs(M))/elapsed,
                             M_ess_s=ess(M)/elapsed,sign_changes=int(np.count_nonzero(nonzero[1:]*nonzero[:-1]<0))))
        data.sort(key=lambda row: (row['L'],row['T'],row['h'],row['seed'],row['arm']))
        with path.open('w',newline='') as f:
            w=csv.DictWriter(f,fieldnames=list(data[0]))
            w.writeheader()
            w.writerows(data)
        groups = defaultdict(dict)
        for row in data:
            groups[row['L'],row['T'],row['h'],row['seed']][row['arm']]=row
        for condition in sorted({k[:3] for k in groups}):
            subset=[g for k,g in groups.items() if k[:3]==condition]
            print(condition, *[(a, round(float(np.median([g[a]['energy_ess_s']/g['local']['energy_ess_s']
                                                           for g in subset])),2))
                               for a in ('path4','path8','wolff')], flush=True)


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    p.add_argument('--benchmark', type=Path)
    p.add_argument('--seconds', type=float, default=.35)
    a = p.parse_args()
    if not a.seconds > 0:
        p.error('--seconds must be positive')
    exact()
    if a.benchmark:
        benchmark(a.benchmark,a.seconds)
