"""Exact finite illustrations for Minimum spherical null designs.

Python 3.8+, standard library. Run with assertions enabled.
Rational coordinates are used before the stated common linear rescalings.
This is not a proof of the general classification.
"""

from fractions import Fraction as Q
from itertools import combinations_with_replacement
from math import prod


def minimum(t, r):
    k, residue = divmod(r, 3)
    return 2 * k * (t + 1) + (0, 2 * t - 2, 2 * t)[residue]


def check_bounds():
    """Minimize the component estimates over sums of component ranks."""
    for t in range(2, 21):
        dp = {0: 0}
        for r in range(3, 81):
            costs = []
            for s in range(3, r + 1):
                if r - s in dp:
                    cost = 4 * t if s == 4 else (s - 1) * t + 2
                    costs.append(dp[r - s] + cost)
            dp[r] = min(costs)
            assert dp[r] == minimum(t, r)
            if r > 3:
                assert dp[r] > dp[r - 1]
    print("Component minima agree for 2 <= t <= 20, 3 <= R <= 80.")


def add_row(basis, values):
    """Update an echelon basis of row vectors over the rationals."""
    row = list(map(Q, values))
    for j, a in enumerate(row):
        if not a:
            continue
        if j not in basis:
            basis[j] = [x / a for x in row]
            return
        pivot = basis[j]
        for k in range(j, len(row)):
            row[k] -= a * pivot[k]


def check_nodes(label, samples, t, r, sphere):
    """Check all monomials, exact ranks and the size of the support."""
    x, w = zip(*samples)
    assert len(set(x)) == len(x) == minimum(t, r)
    assert all(w) and all(sphere(p) for p in x)
    basis = {}
    ranks = []
    for degree in range(t + 1):
        for exps in combinations_with_replacement(range(len(x[0])), degree):
            row = [prod(p[j] for j in exps) for p in x]
            assert sum(a * b for a, b in zip(row, w)) == 0
            add_row(basis, row)
        ranks.append(len(basis))
    assert ranks[1] == r and ranks[-1] == len(x) - 1
    if r != 4:
        assert ranks == [(r - 1) * j + 1 for j in range(t + 1)]
    print(f"{label}   t={t}  R={r}  N={len(x)}  ranks={ranks}")


def layers():
    # The unit sphere coordinates are (x, sqrt(3)*y, z)/sqrt(5).
    # F=x^2+3y^2+z^2-5, G=z^2-1, H=y(x^2-y^2).
    samples = []
    ring = [(2, 0), (1, 1), (-1, 1), (-2, 0), (-1, -1), (1, -1)]
    for j, (x, y) in enumerate(ring):
        for z in (-1, 1):
            w = z * (-1)**j
            assert z*z == 1 and y*(x*x - y*y) == 0
            jacobian = -4*z*x*(x*x - 9*y*y)
            assert w * jacobian == -32
            samples.append(((x, y, z), w))
    check_nodes("Two hexagons", samples, 3, 4,
                lambda p: p[0]**2 + 3*p[1]**2 + p[2]**2 == 5)


def curve(t, m):
    # Frequencies 1,...,m on a circle parametrized by tan(theta/2).
    # The common radius is sqrt(m). The form a(s) is (1+s^2)^m.
    nodes = range(2 * m * t + 2)
    result = []
    for s in nodes:
        den = 1 + s*s
        c, h = Q(1 - s*s, den), Q(2*s, den)
        u, v = 1, 0
        coords = []
        for _ in range(m):
            u, v = c*u - h*v, h*u + c*v
            coords.extend((u, v))
        weight = Q(den**(m*t), prod(s - r for r in nodes if r != s))
        result.append((tuple(coords), weight))
    return result


def two_circles(t):
    # Common radius sqrt(2), shared node (1,0,1,0), opposite signs.
    samples = curve(t, 1)
    assert samples[0][0] == (1, 0)
    return [(x + (1, 0), w) for x, w in samples[1:]] + [
        ((1, 0) + x, -w) for x, w in samples[1:]]


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so the checks are enabled.")
    check_bounds()
    layers()
    for t in (3, 4):
        for m in (1, 2, 3):
            check_nodes("Single curve", curve(t, m), t, 2*m + 1,
                        lambda p: sum(x*x for x in p) == m)
        check_nodes("Two circles ", two_circles(t), t, 5,
                    lambda p: sum(x*x for x in p) == 2)


if __name__ == "__main__":
    main()
