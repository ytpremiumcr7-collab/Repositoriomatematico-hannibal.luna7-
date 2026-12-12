"""Certified binary B2 root brackets and a branch-selection regression.

The interval certificate uses rational arithmetic; the two solver trajectories
are separate floating-point regressions. No third-party dependencies.
"""
from fractions import Fraction
from math import exp, factorial, log, log1p

F = Fraction
T0 = F(1, 20)
COEFFICIENT = 2
# Rational bounds for three distinct roots, tight enough to check solver branches.
BRACKETS = tuple((F(lo), F(hi)) for lo, hi in (
    ("0.05000008657", "0.05000008658"),
    ("0.26508662804", "0.26508662805"),
    ("1.29829331577", "1.29829331578"),
))


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def enclose_exp_neg(x):
    """Taylor bound for exp(-x), range-reduced so successive terms decrease."""
    require(0 <= x <= 20, "temperature is outside the certificate domain")
    y = x / 16
    order = 31
    partial = sum(((-y) ** j / factorial(j) for j in range(order + 1)), F(0))
    upper = partial + y ** (order + 1) / factorial(order + 1)
    require(0 < partial <= upper <= 1, "invalid Taylor bounds")
    # Round outwards to cap denominator growth before the logarithm series.
    scale = 10**24
    return F((partial**16 * scale) // 1, scale), F(
        -((-upper**16 * scale) // 1), scale)


def enclose_log1p(x):
    require(0 <= x <= 1, "outside logarithm certificate domain")
    q = x / (2 + x)
    # log(1+x) = 2 atanh(q). Majorize the remaining terms geometrically.
    n = 16
    partial = 2 * sum((q**(2*j+1) / (2*j+1) for j in range(n)), F(0))
    return partial, partial + 2*q**(2*n+1) / ((2*n+1)*(1-q*q))


def entropy_bounds(t):
    x = 1/t
    lo, hi = enclose_exp_neg(x)
    return (enclose_log1p(lo)[0] + x*lo/(1+lo),
            enclose_log1p(hi)[1] + x*hi/(1+hi))


def residual_bounds(t):
    lo, hi = entropy_bounds(t)
    return t - T0 - COEFFICIENT*hi, t - T0 - COEFFICIENT*lo


def sign(t):
    lo, hi = residual_bounds(t)
    if lo > 0:
        return 1
    if hi < 0:
        return -1
    raise AssertionError(f"uncertified residual sign at {t}")


def entropy(t):
    x = 1/t
    q = exp(-x)
    return log1p(q)+x*q/(1+q)


def iteration():
    t = float(T0)
    for _ in range(1000):
        new = float(T0)+COEFFICIENT*entropy(t)
        if new == t:
            return t
        t = new
    raise AssertionError("direct iteration did not stabilize")


def bisect(lo, hi):
    def g(t):
        return t-float(T0)-COEFFICIENT*entropy(t)

    require(g(lo) < 0 < g(hi), "invalid bisection bracket")
    for _ in range(56):
        mid = lo + (hi-lo)/2
        if g(mid) <= 0:
            lo = mid
        else:
            hi = mid
    return lo + (hi-lo)/2


def enclosed(t, bracket):
    return bracket[0] < F.from_float(t) < bracket[1]


def main():
    wide = (T0, F(1, 10), F(1, 2), F(2))
    require(tuple(map(sign, wide)) == (-1, 1, -1, 1), "wide bracket sign failure")
    expected = ((-1, 1), (1, -1), (-1, 1))
    for (lo, hi), (a, b), signs in zip(BRACKETS, zip(wide, wide[1:]), expected):
        require(a < lo < hi < b, "tight bracket not in its wide bracket")
        require((sign(lo), sign(hi)) == signs, "tight bracket sign failure")
    # Certify that the *first* full-bracket bisection step discards the lower
    # two roots. Its midpoint is T0 + log(2), which belongs to (.74,.75).
    log2_lo, log2_hi = enclose_log1p(F(1))
    m_lo, m_hi = F(74, 100), F(75, 100)
    require(m_lo < T0+log2_lo <= T0+log2_hi < m_hi, "midpoint not enclosed")
    # H(T) increases, so one upper bound controls all points in this interval.
    require(m_hi - T0 - COEFFICIENT*entropy_bounds(m_lo)[0] < 0,
            "midpoint sign not certified")
    # For the exact upper endpoint U, T0+2*log2_lo <= U <= T0+2*log2_hi.
    require(log2_lo > entropy_bounds(T0+2*log2_hi)[1],
            "upper endpoint sign not certified")

    least = iteration()
    whole_bracket = bisect(float(T0), float(T0) + COEFFICIENT*log(2))
    # A deliberately isolated first root is suitable for branch-safe bisection.
    isolated = bisect(float(wide[0]), float(wide[1]))
    require(enclosed(least, BRACKETS[0]), "direct iteration did not select the least root")
    require(enclosed(isolated, BRACKETS[0]), "isolated bisection lost the least root")
    require(enclosed(whole_bracket, BRACKETS[2]), "whole-bracket bisection lost its branch")
    print("Exact rational root brackets:", ", ".join(
        f"({float(lo):.11f}, {float(hi):.11f})" for lo, hi in BRACKETS))
    for name, t in (("direct iteration", least), ("isolated bisection", isolated),
                    ("whole-bracket bisection", whole_bracket)):
        print(f"{name}: T={t:.12f}, higher-logit probability={1/(1+exp(-1/t)):.12f}")


if __name__ == "__main__":
    main()
