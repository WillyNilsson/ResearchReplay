#!/usr/bin/env python3
"""Exhaustive small checks for the fixed-base obstruction. No arithmetic input."""
from itertools import combinations, product


def dot(x, y):
    return bin(x & y).count('1') % 2


def span(values):
    out = {0}
    for v in values:
        out |= {w ^ v for w in out}
    return frozenset(out)


def four_term(r):
    # All alternating forms on a binary plane are given by one bit.
    # Enumerate functions with value one at zero. Verify the four-twist
    # relation gives exactly the translated linear functions.
    n = 2**r
    linear = {tuple(1 ^ dot(x, d) for x in range(n)) for d in range(n)}
    valid = set()
    for vals in product(range(2), repeat=n-1):
        a = (1, *vals)
        if all(a[0]^a[x]^a[y]^a[x^y] == 0 for x, y in combinations(range(1, n), 2)):
            assert sum(2 for t in a[1:] if not t) <= n
            valid.add(a)
    assert valid == linear
    return len(valid)


def triples():
    # 0 is trivial, 1,2,3 are the labelled lines, 4 is the whole plane.
    subs = [span(()), *(span([i]) for i in (1, 2, 3)), span([1, 2])]
    basic = set()
    allowed = set()
    for a, b, c, t in product(range(5), repeat=4):
        if not (subs[a] | subs[b] | subs[c]) <= subs[t]:
            continue
        key = (*sorted([a, b, c]), t)
        basic.add(key)
        # An admissible nonempty triple must have a repeated proper line.
        if a*b*c and not any([a, b, c].count(i) >= 2 for i in (1, 2, 3)):
            continue
        allowed.add(key)
    assert len(basic) == 48 and len(allowed) == 40
    print("Biquadratic lists up to relabelling the fields", len(basic))
    print("Excluded by the linear obstruction", len(basic-allowed))
    print("Lists left by this necessary test", len(allowed))


def changing_spaces():
    # Reproduce the varying-subspace linear counterexample after Theorem 8.
    def symp(x, y):
        return dot(x & 3, y >> 2) ^ dot(y & 3, x >> 2)
    assert all(any(symp(x, y) for y in range(16)) for x in range(1, 16))
    dims = []
    for chi in range(8):
        U = [x for x in range(16) if all(not dot(x, form)
             for i, form in enumerate([1, 2, 3]) if chi & (1 << i))]
        rad = [x for x in U if all(dot(chi, 7) or not symp(x, y) for y in U)]
        dim = len(rad).bit_length()-1
        assert 1 << dim == len(rad)
        dims.append(dim)
    assert dims == [0, 3, 3, 2, 3, 2, 2, 2]
    print("Abstract radical count", sum(dims), "versus 16")
    print("This is not an arithmetic counterexample.")


if __name__ == "__main__":
    print("Four-term functions in ranks 1 through 4", [four_term(r) for r in range(1, 5)])
    triples()
    changing_spaces()
