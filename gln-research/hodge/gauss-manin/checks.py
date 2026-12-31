#!/usr/bin/env python3
"""Finite consistency checks for the cyclic filtration and jet formulas.

All computations use integers or rational numbers. The exterior-algebra
checks use two base variables and two relative variables. The jet
checks use two commuting nilpotent connections on a split filtration.
These tests can detect indexing or sign mistakes in the local formulas.
They do not test comparison theorems, spectral sequences, or operator ideals.
"""

from collections import defaultdict
from fractions import Fraction
from itertools import product
from math import comb


def tally(entries):
    results = defaultdict(int)
    for key, coefficient in entries:
        results[key] += coefficient
    return {key: value for key, value in results.items() if value}


def extend(operator, vector):
    return tally((target, c * d) for source, c in vector.items()
                 for target, d in operator(source))


def change(key, index, increment):
    return tuple(value + increment * int(i == index)
                 for i, value in enumerate(key))


# A monomial is (coefficient multi-index, wedge mask, y multi-index, j).
def differential(monomial):
    powers, mask, alpha, j = monomial
    for i, power in enumerate(powers):
        if (mask >> i) & 1:
            continue
        sign = (-1)**((mask % (1 << i)).bit_count())
        wedge = mask | (1 << i)
        if i < 2 and alpha[i]:
            yield (powers, wedge, change(alpha, i, -1), j), sign * alpha[i]
        if j and power:
            yield (change(powers, i, -1), wedge, alpha, j-1), sign * power


def taylor(c):
    def act(monomial):
        powers, mask, alpha, j = monomial
        for a in range(min(c[0], j)+1):
            for b in range(min(c[1], j-a)+1):
                coeff = (-1)**(a+b) * comb(c[0], a) * comb(c[1], b)
                pp = (powers[0]+c[0]-a, powers[1]+c[1]-b, *powers[2:])
                yield (pp, mask, (alpha[0]+a, alpha[1]+b), j-a-b), coeff
    return act


def invariants(monomial):
    _, mask, alpha, j = monomial
    p, s = mask.bit_count(), sum(alpha)
    return 3*j+2*s, p+s+j, p+2*s+2*j


def check_forms():
    total = 0
    for j in range(5):
        for a, b in product(range(5), repeat=2):
            if 3*j+2*(a+b) > 15:
                continue
            for mask in range(16):
                x = ((2, 1, 1, 3), mask, (a, b), j)
                cost, w, n = invariants(x)
                dx = tally(differential(x))
                tx = tally(taylor((2, 1))(x))
                for terms, new_degree in ((dx, n-1), (tx, n)):
                    for y in terms:
                        cy, wy, ny = invariants(y)
                        assert cy <= cost and wy == w and ny == new_degree
                assert not extend(differential, dx)
                assert extend(differential, tx) == extend(taylor((2, 1)), dx)
                assert extend(taylor((1, 3)), tx) == tally(taylor((3, 4))(x))
                total += 1
    print(f"Exterior differential and scalar Taylor action on {total} monomials")


def b(P, s):
    return max(0, (P+1-2*s)//3)


def check_bounds():
    for P in range(2, 151):
        for j in range(P):
            s = (P-2-3*j)//2
            if s >= 0:
                assert 2*j+2*s <= P-j-2
            assert 2*j+2*max(0, s+1)+1 >= P-j
        for s in range(P):
            assert b(P, s) - b(P, s+1) in (0, 1)
            assert b(P, s) == sum(1 for j in range(P) if 3*j+2*s <= P-2)
    for P, w, s, r in product(range(2, 21), range(-4, 17), range(11), range(5)):
        allowed = {w-s-r-j for j in range(7) if 3*j+2*s <= P-2 and w-s-r-j >= 0}
        assert allowed == set(range(max(0, w+1-s-b(P, s)-r), w+1-s-r))
    print("Hopf row, first omitted cell, and Hodge quotient bounds")


def rank(rows):
    basis = {}
    for row in rows:
        row = dict(row)
        while row:
            key = max(row)
            c = row[key]
            if key not in basis:
                basis[key] = {k: Fraction(v, c) for k, v in row.items()}
                break
            for k, v in basis[key].items():
                row[k] = row.get(k, 0) - c*v
                if not row[k]:
                    del row[k]
    return len(basis)


def check_jets():
    # F^p is spanned by e_{r,t} with r+t >= p.
    # The commuting operators lower r or t by one, killing out-of-range terms.
    size = 0
    for P, a, m, n in product(range(2, 17), range(-1, 10), range(4), range(3)):
        indices = list(product(range(m+1), range(n+1)))
        cols = []
        rows = defaultdict(dict)
        for s in range((P-2)//2+1):
            for p, q in indices:
                if not a-s-b(P, s) <= p+q < a-s:
                    continue
                for l in range(s+1):
                    alpha = (l, s-l)
                    k = len(cols)
                    cols.append((p, q, alpha))
                    for i in range(2):
                        if (p, q)[i]:
                            dst = change((p, q), i, -1)
                            rows[i, dst, alpha][k] = 1
                        if alpha[i]:
                            assert a-s-b(P, s-1) <= p+q < a-s
                            rows[i, (p, q), change(alpha, i, -1)][k] = alpha[i]
        # Rank of kernel projection to s=0 by subtracting kernel at v_0=0.
        row_list = list(rows.values())
        r = rank(row_list)
        row_list.extend({k: 1} for k, (_, _, alpha) in enumerate(cols)
                        if not sum(alpha))
        got = rank(row_list) - r
        first_absent = (P-2)//2+1
        expected = sum(1 for p, q in indices if p+q < a and
                       all(p+q-s >= a-s-b(P, s)
                           for s in range(min(first_absent, p+q)+1)))
        assert got == expected, (P, a, m, n, got, expected)
        size += 1
    print(f"Projected first-page kernels versus all jet tests on {size} split examples")


if __name__ == "__main__":
    check_forms()
    check_bounds()
    check_jets()
