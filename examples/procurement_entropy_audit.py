"""Synthetic, dependency-free checks for bid entropy and pairwise geometry.

Amounts are positive integers in a common smallest currency unit. No records
are classified: the z statistic and the empirical tail are triage only.
"""

from collections import Counter
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from math import fsum, isclose, isfinite, log
from statistics import mean, median, stdev


def require(ok, message):
    if not ok:
        raise AssertionError(message)


def validate_bids(amounts):
    bids = tuple(amounts)
    if len(bids) < 2 or any(type(x) is not int or x <= 0 for x in bids):
        raise ValueError("at least two strictly positive integer amounts required")
    return bids


def bid_entropy(amounts):
    """H and D = log(n)-H in nats; scale before conversion to float."""
    bids = validate_bids(amounts)
    scale = max(bids)
    scaled = [amount / scale for amount in bids]
    denominator = fsum(scaled)
    shares = [amount / denominator for amount in scaled]
    h = fsum(-p * log(p) for p in shares if p)
    return h, max(0.0, log(len(bids)) - h)


def bid_pair_gaps(amounts):
    """Permutation-invariant multiset of exact bounded pairwise gaps."""
    bids = validate_bids(amounts)
    return tuple(sorted(Fraction(abs(a-b), max(a,b)) for a, b in combinations(bids, 2)))


def pair_summary(amounts, *, near=Fraction(1, 100)):
    if not 0 <= near < 1:
        raise ValueError("near threshold must be in [0,1)")
    gaps = bid_pair_gaps(amounts)
    return min(gaps), median(gaps), Fraction(sum(g <= near for g in gaps), len(gaps))


def low_z(score, reference):
    """Descriptive, not a p-value; fit on the reference only; no score if σ=0."""
    reference = tuple(reference)
    if (len(reference) < 2 or not isfinite(score)
            or not all(map(isfinite, reference))):
        raise ValueError("two or more finite reference scores required")
    sigma = stdev(reference)
    return None if sigma == 0 else (score - mean(reference)) / sigma


def empirical_low_tail(score, calibration):
    """Finite-sample rank p-value under within-stratum exchangeability."""
    calibration = tuple(calibration)
    if not calibration or not isfinite(score) or not all(map(isfinite, calibration)):
        raise ValueError("nonempty finite calibration data required")
    return Fraction(1 + sum(x <= score for x in calibration), 1 + len(calibration))


def auc(scores, labels):
    """Exact midrank AUC; larger score predicts the independently defined class."""
    scores, labels = tuple(scores), tuple(labels)
    if len(scores) != len(labels) or not all(map(isfinite, scores)):
        raise ValueError("scores and labels must be finite, aligned observations")
    if any(type(label) is not int or label not in (0, 1) for label in labels):
        raise ValueError("binary adjudicated labels required")
    n_pos = sum(labels)
    n_neg = len(labels) - n_pos
    if not n_pos or not n_neg:
        raise ValueError("both independently defined classes are required")
    score_counts = {}
    for score, label in zip(scores, labels):
        score_counts.setdefault(score, Counter())[label] += 1
    wins2 = 0
    neg_before = 0
    for score in sorted(score_counts):
        pos, neg = score_counts[score][1], score_counts[score][0]
        wins2 += pos * (2 * neg_before + neg)
        neg_before += neg
    return Fraction(wins2, 2 * n_pos * n_neg)


def run_checks():
    checked = 0
    for n in range(2, 6):
        for bids in product(range(1, 6), repeat=n):
            h, d = bid_entropy(bids)
            g = bid_pair_gaps(bids)
            scaled = tuple(x * 10**40 for x in bids)
            for other in (bids[::-1], bids[1:]+bids[:1], scaled):
                require(bid_entropy(other) == (h, d), "entropy changed by scale or permutation")
                require(bid_pair_gaps(other) == g, "pair gaps changed by scale or permutation")
            require(0 < h <= log(n) + 2e-15 and d >= 0, "entropy range")
            relative = [n*x/sum(bids) for x in bids]
            cv2 = fsum((u-1)**2 for u in relative)/n
            require(cv2/(2*max(relative))-2e-15 <= d <= cv2/(2*min(relative))+2e-15,
                    "entropy deficit–CV sandwich")
            uniform = len(set(bids)) == 1
            require((g[-1] == 0) == uniform, "pair gaps zero iff all bids equal")
            require(isclose(h, log(n), abs_tol=2e-15, rel_tol=0) == uniform,
                    "maximum entropy iff all bids equal on finite fixture")
            require(len(g) == n*(n-1)//2, "pair count")
            expected = sum(c*(c-1)//2 for c in Counter(bids).values())
            require(g.count(0) == expected, "ties indexed by equal-price multiplicities")
            require(bid_entropy([x+10 for x in bids])[0] + 2e-15 >= h,
                    "adding a common positive offset should not decrease entropy")
            checked += 1
    require(bid_entropy([1, 1])[0] > bid_entropy([1, 10])[0],
            "binary low entropy is unequal prices, not near-ties")
    for high in range(2, 201):
        require(bid_entropy([1, high-1])[0] > bid_entropy([1, high])[0],
                "binary entropy is strictly decreasing in its ratio")
    require(bid_entropy([1, 10**500])[0] == 0, "underflow limit control")
    require(pair_summary([100, 100, 100, 100, 1])[1] == 0,
            "the median pair gap can stay zero despite a low-price outlier")
    require(pair_summary([100, 101, 102])[1] < pair_summary([200, 201, 202])[1] * 3,
            "relative gaps should reflect comparable scales")
    # Homometric distinct log-bid shapes: even the full unlabeled pair multiset
    # does not in general reconstruct the bids up to scale/permutation/reflection.
    a = (0, 1, 4, 10, 12, 17)
    b = (0, 1, 8, 11, 13, 17)
    require(a != b and a != tuple(17-x for x in reversed(b)), "invalid homometric fixture")
    require(bid_pair_gaps(2**x for x in a) == bid_pair_gaps(2**x for x in b),
            "homometric pair distributions should coincide")
    require(abs(bid_entropy(2**x for x in a)[0] - bid_entropy(2**x for x in b)[0]) > 0.1,
            "same pair multiset need not imply same entropy")
    require(low_z(0.5, [1, 1, 1]) is None, "zero σ must not silently flag")
    require(low_z(0, [1, 2, 3]) == -2, "threshold is strict")
    require(low_z(0, [1, 1.5, 2]) < -2, "synthetic triage flag")
    rank_cases = 0
    # Conditional on an exchangeable multiset, the test index is uniform.
    for size in range(2, 9):
        for scores in combinations_with_replacement(range(4), size):
            ranks = [empirical_low_tail(x, scores[:i]+scores[i+1:])
                     for i, x in enumerate(scores)]
            for k in range(size+1):
                alpha = Fraction(k, size)
                require(Fraction(sum(p <= alpha for p in ranks), size) <= alpha,
                        "tied ranks must be superuniform")
            rank_cases += 1
    require(empirical_low_tail(0, [1]*18) > Fraction(1, 20), "resolution control")
    require(empirical_low_tail(0, [1]*19) == Fraction(1, 20), "smallest attainable tail")
    require(empirical_low_tail(1, [1]*19) == 1, "ties must be conservative")
    require(auc((3, 3, 1), (1, 0, 0)) == Fraction(3, 4), "AUC midrank ties")
    # All lots have equal price shares. Raw entropy still separates sizes.
    equal_price_sizes = (2, 2, 3, 3)
    artificial_scores = [-bid_entropy((100,)*n)[0] for n in equal_price_sizes]
    require(auc(artificial_scores, tuple(int(n == 2) for n in equal_price_sizes)) == 1,
            "size-defined labels can produce a perfect but meaningless AUC")
    require(auc(artificial_scores, (1, 0, 1, 0)) == Fraction(1, 2),
            "balanced fixture labels should show no skill")
    # Compare the algorithm with brute force on all score/label configurations.
    auc_cases = 0
    for scores in product(range(3), repeat=4):
        for labels in product(range(2), repeat=4):
            pos = [s for s, y in zip(scores, labels) if y]
            neg = [s for s, y in zip(scores, labels) if not y]
            if pos and neg:
                exact = _auc_by_pairs(pos, neg)
                require(auc(scores, labels) == exact, "AUC differs from pairwise definition")
                auc_cases += 1
    for bad in ([], [1], [0, 1], [-1, 1], [True, 10], [1, float("nan")]):
        try:
            bid_entropy(bad)
        except ValueError:
            pass
        else:
            raise AssertionError("invalid prices accepted")
    print(f"OK: {checked} bid vectors, {rank_cases} tied-rank multisets, {auc_cases} label/score AUC checks")
    print("Synthetic controls only; no corpus labels, procurement performance, or accusations.")


def _auc_by_pairs(pos, neg):
    return Fraction(sum(2*(p > n) + (p == n) for p in pos for n in neg),
                    2*len(pos)*len(neg))


if __name__ == "__main__":
    run_checks()
