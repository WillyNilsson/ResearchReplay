#!/usr/bin/env python3
"""Finite checks for Weighted odd spindles. All arithmetic is exact."""
from fractions import Fraction as F
from itertools import product
from math import gcd


def circle(t):
    return (1-t*t)/(1+t*t), 2*t/(1+t*t)


def hyperbola(t):
    return (1/t+t)/2, (1/t-t)/2


def edge_check():
    grid = [F(i, 8) for i in range(9)]
    count = 0
    for v, w, t, u in product(grid, grid, grid[1:-1:2], grid[1:-1:2]):
        x, h = circle(v)
        z, k = circle(w)
        c, s = hyperbola(t)
        d, q = hyperbola(u)
        for y in [z, -z]:
            if y > x:
                continue
            A, C = (1+x)*(1-y), (1-x)*(1+y)
            g = (c*x+d*y)**2 + (s*h+q*k)**2
            # Expand both roots by using sqrt(A*C)=h*k.
            lo, hi = (c-1)*(d-1), (c+1)*(d+1)
            assert (c+d-x+y)**2-g == hi*C+lo*A-2*s*q*h*k
            if C*hi >= A*lo and x < 1 and y > -1:
                assert g > (c+d-2+abs(x+y))**2
            if C*hi <= A*lo:
                p = (c*x-1)/(c-x)
                assert y <= p <= x
                assert d*(p-y) >= 1-p*y and c*(x-p) == 1-p*x
            count += 1
    return count


def patterns(n):
    for j in range(n):
        yield tuple((-1)**((i-j-1) % n) for i in range(n))


def support(n):
    ts = [1-F(1, 2*n), 1-F(3, 2*n)] + [1-F(1, n)]*(n-2)
    c, s = zip(*(hyperbola(t) for t in ts))
    r = [a/b for a, b in zip(c, s)]
    alpha = sum(s)
    assert r[0] != r[1] and sum(c)-n+1 == alpha
    denom = 1
    for a in [alpha, *c]:
        denom = denom*a.denominator//gcd(denom, a.denominator)
    assert all((a*denom).denominator == 1 for a in [alpha, *c])
    lines = list(patterns(n))
    assert len(set(lines)) == n
    assert sum(c[i]*r[i] - 1/s[i] for i in range(n)) == alpha
    for j, p in enumerate(lines):
        assert sum(p) == 1 and p[j]+p[(j+1) % n] == 2
        assert sum(abs(p[i]-p[i-1]) for i in range(n)) == 2*(n-1)
        assert all(p[i]+p[(i+1) % n] == 0 for i in range(n) if i != j)
    budgets = []
    for i in range(n):
        pair = tuple(r[i]/2+F(sum(1+h*p[i] for p in lines), 2*n)
                     for h in (1, -1))
        assert pair[0]-pair[1] == F(1, n) and min(pair) > 0
        budgets.append(pair)
    # Independent evaluation of the two objectives.
    cost = sum(a*sum(pair) for a, pair in zip(c, budgets))
    assert cost == 2*alpha+sum(1/b for b in s)+(n-1)
    return denom

def cut_tests():
    tested = 0
    for n in (3, 5, 7, 9):
        sign = list(product((-1, 1), repeat=n))
        def cut(p, w):
            return sum(w[i] for i in range(n) if p[i] != p[(i+1) % n])
        for shift in range(7):
            w = tuple(1+(i*i+shift*i+3*shift) % 7 for i in range(n))
            assert max(cut(p, w) for p in sign) == sum(w)-min(w)
            d = tuple(w[i]+w[i-1] for i in range(n))
            for alpha in (1, 6, 12):
                # Numerators for 2*B times the cut-optimal capacities
                B = sum(w)
                Y = max(B, alpha+B-min(w))
                for p in sign:
                    assert 2*B*(alpha+cut(p, w)) <= 2*B*Y
                    # Hubs both on the negative side of the cut
                    assert B*cut(p, w) <= Y*sum(d[i] for i in range(n) if p[i] == 1)
                    tested += 2
        # Coarea conclusion on a ternary grid
        opt = set()
        for p in product((-1, 0, 1), repeat=n):
            if sum(abs(p[i]-p[i-1]) for i in range(n)) == 2*(n-1):
                assert sum(p) <= 1
                if sum(p) == 1:
                    opt.add(p)
        assert opt == set(patterns(n))
    return tested


def bridge():
    e = [(i, (i+1) % 3, F(1)) for i in range(3)]
    e += [(i+3, j+3, w) for i, j, w in e]+[(2, 3, F(1, 10))]
    d = [sum(w for i, j, w in e if k in (i, j)) for k in range(6)]
    y = [F(5, 8)*v if k < 3 else v/2 for k, v in enumerate(d)]
    m = max(sum(w for i, j, w in e if p[i] != p[j])
            for p in product((0, 1), repeat=6))
    assert m == F(41, 10) and sum(y)-m == F(221, 80)
    assert sum(F(3, 8)*v for v in d[:3]) == F(183, 80)
    r, h = F(401, 40), F(399, 40)
    assert r*r == 1+h*h
    x = [-1, -1, 1]
    def distance(i, j):
        if i >= 3 and j >= 3:
            return 2*h
        return r if max(i, j) >= 3 else abs(x[i]-x[j])
    S = sum(w*distance(i, j) for i, j, w in e)
    val = sum(y[:3])+sum(y[3:])*r-S/2
    assert val == F(157, 80) < 2
    return val


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions for this check.")
    print("Pair calculations", edge_check())
    print("Cut comparisons", cut_tests())
    for n in range(3, 102, 2):
        denominator = support(n)
    print("Certificate constructions for all 50 odd lengths from 3 to 101 passed.")
    print("Two triangles, normalized residual", bridge(), "< 2")
