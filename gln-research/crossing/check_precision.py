#!/usr/bin/env python3
"""Finite checks for Precision.tex. No packages or floating-point arithmetic."""
from fractions import Fraction as Q
from itertools import product
from random import Random


def profiles():
    # Compute the maxima on a grid independently of the endpoint reduction.
    # All edge budgets, diagonal lengths and L are scaled by n.
    rng = Random(727413)
    num = 0
    for _ in range(600):
        n = rng.randrange(2, 13)
        a, b, c, d, s = [rng.randrange(n+1) for _ in range(5)]
        L = rng.randrange(-2, 2*n+3)

        def data(x, y):
            return (x+y-c-d-2*(s+min(a, b)),
                    max(0, x-c)**2 + max(0, y-d)**2 - (s+a+b)**2)

        def worst(pairs):
            return tuple(map(max, zip(*(data(i, j) for i, j in pairs))))

        x, y = min(n, max(0, L)), min(n, max(0, L-n))
        full = worst((i, j) for i in range(n+1) for j in range(n+1)
                     if i+j <= max(0, L))
        assert worst([(x, y), (y, x)]) == full
        num += 1
    print("Endpoint tests on six-edge budgets:", num)


def curves():
    interior = 0
    for k in range(1, 257):
        B = Q(k, 128)
        u = 2*B-1
        if u <= 0:
            assert max(Q(0), u) == 0
        elif B*B-B < Q(1, 4):
            r = u*u/(4*B)
            assert 0 < u-r < 1
            assert (1+r)**2 == 1+(u-r)**2
            assert (1+r)**2 <= 1+min(1, u)**2
            interior += 1
        else:
            assert (2*B-1)**2 >= 2
    checks = 0
    for m in range(25):
        a = Q(m, 100)
        global_pass = 2*(1-a)**2 <= (1+2*a)**2
        for k in range(1, 151):
            B = Q(k, 100)
            x, y = min(1, 2*B), max(0, min(1, 2*B-1))
            tests = (max(0, x-a)**2+max(0, y-a)**2 <= (1+2*a)**2)
            equivalent = global_pass or max(0, 2*B-1-a)**2 <= 6*a+3*a*a
            assert tests == equivalent
            checks += 1
    print("Fixed point grid: 256 rates,", interior, "interior roots.")
    print("Equal allowance transitions:", checks)


def layers():
    # An explicit sign-Gram path to 8-by-8 equality. The proof uses
    # probabilistic existence for large widths, not these particular signs.
    def sign(i, j):
        return 1-2*(bin(i & j).count("1") % 2)
    I = list(product(range(8), repeat=2))
    gram = [[Q(0)]*len(I)] + [
        [Q(sum(sign(i, k)*sign(j, k) for k in range(m)), m) for i, j in I]
        for m in (1, 2, 4, 8)]
    assert gram[-1] == [int(i == j) for i, j in I]
    delta = [[v-u for u, v in zip(prev, nxt)] for prev, nxt in zip(gram, gram[1:])]
    # All coordinates of the product, at each triangular truncation.
    # Scale by 8 so the following arithmetic is integral.
    D = [[int(8*v) for v in row] for row in delta]
    assert all(8*v == u for row, rr in zip(delta, D) for v, u in zip(row, rr))
    count = 0
    for i, j in product(range(len(I)), repeat=2):
        full = 64*int(gram[-1][i])*int(gram[-1][j])
        sums = [0]*7
        bounds = [0]*7
        for a, b in product(range(4), repeat=2):
            z = D[a][i]*D[b][j]
            sums[a+b] += z
            bounds[a+b] += abs(z)
        assert sum(sums) == full
        for h in range(1, 8):
            assert abs(sum(sums[:h])-full) <= sum(bounds[h:])
            count += 1
    print("Telescoping and triangular truncations:", count)


def rounding():
    # Directly enumerate independent choices for four fractional coefficients.
    fractions = [Q(1, 4), Q(1, 3), Q(3, 5), Q(9, 10)]
    rows = [(1, 2, 1, -3), (0, 1, 0, 1), (-1, 2, 3, 7), (0, 0, -2, 4)]
    total = Q(0)
    for choices in product(range(2), repeat=4):
        prob = Q(1)
        for t, bit in zip(fractions, choices):
            prob *= t if bit else 1-t
        error = [sum((t-b)*x for t, b, x in zip(fractions, choices, col))
                 for col in zip(*rows)]
        total += prob*sum(e*e for e in error)
    assert total == sum(t*(1-t)*sum(x*x for x in row) for t, row in zip(fractions, rows))
    assert 4*total <= sum(x*x for row in rows for x in row)
    print("Independent rounding second moment:", total)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run Python without -O so assertions are active.")
    profiles()
    curves()
    layers()
    rounding()
