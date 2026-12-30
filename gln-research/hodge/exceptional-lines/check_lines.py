"""Reconstruct the ordered line bundles and test finite assertions in lines.tex.

Python 3.10+ and standard library only. Run with --write to regenerate lines.csv.
All divisor coordinates in the CSV refer to pullback to the blowup.
"""
import csv
import io
import sys
from functools import reduce
from itertools import combinations, product
from math import comb, prod
from operator import xor
from pathlib import Path

PAIRS = ((1, 2), (4, 8), (5, 15), (9, 7), (13, 6))
PLANES = tuple((0, u, v, u ^ v) for u, v in PAIRS)
BASIS = (1, 2, 4, 8)
ELTS = range(1, 16)
PREFIX = (0, 1, 4, 2, 5, 8, 6)
ORDER = PREFIX + tuple(c for c in range(16) if c not in PREFIX)
CENTERS = tuple(product(ELTS, (0, 1)))


def ev(c, g):
    return (c & g).bit_count() & 1


def image(i, g):
    u, v = PAIRS[i]
    return ev(u, g)+2*ev(v, g)


def square(i, g):
    return int(image(i, g) == 3)


def form(i, g, h):
    return square(i, g) ^ square(i, h) ^ square(i, g ^ h)


def fixed(g):
    return next(i for i in range(5) if image(i, g) == 0)


def rank_f2(rows):
    pivots = {}
    for value in rows:
        while value:
            lead = value.bit_length()
            if lead not in pivots:
                pivots[lead] = value
                break
            value ^= pivots[lead]
    return len(pivots)


def group_checks():
    assert sorted(x for plane in PLANES for x in plane[1:]) == list(ELTS)
    forms = [sum(form(i, g, h) << j
                 for j, (g, h) in enumerate(combinations(BASIS, 2)))
             for i in range(5)]
    assert rank_f2(forms) == 4 and reduce(xor, forms) == 0
    assert rank_f2(forms+[2, 16]) == 6  # b13, b24
    for g in ELTS:
        assert sum(not image(i, g) for i in range(5)) == 1
        assert sum(square(i, g) for i in range(5)) % 2 == 0
        for h in ELTS:
            if h != g:
                assert any(form(i, g, h) for i in range(5))
        signs = [ev(c, g) for c in PREFIX]
        assert sum(x != y for x, y in zip(signs, signs[1:])) >= 2
    for plane in PLANES:
        for c in ORDER:
            assert not set(c ^ x for x in plane).issubset(PREFIX)
    # Index-two subgroup used for the degree-two map, factors 2,4,5.
    assert rank_f2((2, 6, 14)) == 3
    assert [[image(i, g) for i in (0, 1, 3, 4)] for g in (2, 6, 14)] == [
        [2, 0, 2, 2], [2, 1, 0, 1], [2, 3, 1, 0]]
    triples = {sum(1 << (x-1) for x in (g, h, g ^ h))
               for g, h in combinations(ELTS, 2)}
    assert len(triples) == 35 and rank_f2(triples) == 11


def linearization_sign(g, orbit):
    # The tensor of the four generator lifts, in increasing bit order.
    carry = sum(ev(v, left)*ev(u, right) for u, v in PAIRS
                for left, right in combinations(BASIS, 2)
                if (left & g) and (right & g))
    imag = sum(square(i, g) for i in range(5))
    return (carry + imag//2 + orbit) & 1


def initial_lines():
    reps = [{max((c ^ u for u in plane), key=ORDER.index) for c in ORDER}
            for plane in PLANES]
    half = []
    for c in ORDER:
        if c == ORDER[-1]:
            half.extend((frozenset(pair), c) for pair in combinations(range(5), 2))
        half.extend((frozenset([i]), c) for i in range(5) if c in reps[i])
        half.append((frozenset(), c))
    assert len(half) == 46 and all(not row[0] for row in half[:7])
    for (i, c), (j, d) in combinations(half, 2):
        weights = [PLANES[k][1:] for k in i-j]
        assert all(reduce(xor, terms, c ^ d) for terms in product(*weights))
    assert all(len(i | j) < 5 for (i, _), (j, _) in product(half, repeat=2))

    def transfer(indices, char, dual):
        degrees = [1-2*(i in indices) if dual else 2*(i in indices)
                   for i in range(5)]
        signs = []
        for g, orbit in CENTERS:
            bit = ev(char, g) ^ (len(indices-{fixed(g)}) & 1)
            if dual:
                bit ^= linearization_sign(g, orbit)
            signs.append(-bit)
        return tuple(degrees+signs)

    lines = [transfer(i, c, False) for i, c in half]
    lines += [transfer(i, c, True) for i, c in reversed(half)]
    # Serre rotation. Four negative normal eigenvalues give positive
    # stabilizer sign on the canonical bundle at every fixed curve.
    return [(-1,)*5+row[5:] for row in lines[-7:]]+lines[:-7]


def mutate(block, t):
    for j in range(len(CENTERS)):
        g, _ = CENTERS[j]
        assert all(row[fixed(g)] == t for row in block)
        signs = [-row[5+j] for row in block]
        assert set(signs) == {0, 1}
        first = signs.index(0)
        second = signs.index(1, first+1)
        out = []
        for k, row in enumerate(block):
            twist = list(row)
            twist[5+j] += 2
            if k >= first:
                out.append(row)
            if k <= first or k == second:
                out.append(tuple(twist))
        assert len(out) == len(block)+2
        block = out
    return block


def collection():
    initial = initial_lines()
    result = mutate(initial[:7], -1)+mutate(initial[7:14], 0)+initial[14:]
    assert len(result) == len(set(result)) == 212
    return result


def euler(y, x):
    # Equivariant Euler number of Hom(y,x) by fixed points downstairs
    # on the product, followed by the correction for vanishing on centers.
    z = [u-v for u, v in zip(x, y)]
    degrees = z[:5]
    ordinary = prod(d+1 for d in degrees)
    trace_twice = 2*ordinary
    correction = 0
    for (g, _), e in zip(CENTERS, z[5:]):
        assert -3 <= e <= 3
        base = degrees[fixed(g)]+1
        trace_twice += base*(-1 if e % 2 else 1)
        # Invariant jets of orders 0 through -e-1 at one orbit.
        for j in range(-e):
            if (e+j) % 2 == 0:
                correction += base*comb(3+j, 3)
    assert trace_twice % 32 == 0
    return trace_twice//32-correction


def backward_check(y, x):
    # With no invariant jets the single possible ambient cohomology group
    # vanishes by Euler. Otherwise test the two cases proved in the text.
    assert euler(y, x) == 0
    z = [a-b for a, b in zip(x, y)]
    if min(z[5:]) >= -1:
        return 0
    if z[:5] == [-1]*5:
        return 1
    assert z[:5] == [0]*5
    assert z[5:].count(-2) == 1 and -3 not in z[5:]
    return 2


def table(rows):
    buf = io.StringIO()
    writer = csv.writer(buf, lineterminator="\n")
    writer.writerow(["index"]+[f"d{i+1}" for i in range(5)]
                    +[f"e_{g}_{orbit}" for g, orbit in CENTERS])
    for i, row in enumerate(rows):
        writer.writerow([i+1, *row])
    return buf.getvalue()


def residue_checks():
    def res(c, d, g, h):
        return (ev(c, g)*ev(d, g) ^ ev(c, g)*ev(d, h) ^ ev(d, g)*ev(c, h))
    witnesses = []
    for g in ELTS:
        hs = [h for h in range(16)
              if all(form(i, g, h) == square(i, g) for i in range(5))]
        assert len(hs) == 2 and hs[0] ^ hs[1] == g
        witnesses.append(hs[0])
        assert all(not res(2, 8, g, h) for h in hs)
    assert witnesses == [8, 0, 5, 2, 0, 0, 2, 0, 0, 2, 2, 5, 5, 6, 6]
    assert [res(1, 4, g, witnesses[g-1]) for g in (1, 2, 3)] == [0, 0, 1]


def local_checks():
    # Coordinates are columns in G corresponding to a local square-class
    # basis. Matrices are binary Hilbert pairings in these bases.
    real = ((1,),)
    odd_one = ((0, 1), (1, 0))
    odd_three = ((1, 1), (1, 0))
    two = ((1, 0, 0), (0, 0, 1), (0, 1, 0))

    def test(mat, cols):
        def symbol(c, d):
            return sum(ev(c, cols[i])*ev(d, cols[j]) for i, row in enumerate(mat)
                       for j, entry in enumerate(row) if entry) % 2
        if not any(symbol(c, d) for c, d in PAIRS):
            return symbol(2, 8)
        return None

    for mat in (real, odd_one, odd_three, two):
        values = {test(mat, cols) for cols in product(range(16), repeat=len(mat))}
        assert values-{None} == ({0, 1} if mat == two else {0})
    assert test(two, (1, 2, 12)) == 1


if __name__ == "__main__":
    group_checks()
    residue_checks()
    local_checks()
    print("Group, subgroup action, residues and 4,624 local tuples checked.")
    rows = collection()
    assert all(euler(x, x) == 1 for x in rows)
    cases = [backward_check(y, x) for x, y in combinations(rows, 2)]
    assert [cases.count(i) for i in range(3)] == [19213, 2111, 1042]
    print("212 diagonal and 22,366 backward Euler entries checked.")
    print("Backward Ext cases: 19,213 without jets, 2,111 acyclic, 1,042 evaluations.")
    path = Path(__file__).with_name("lines.csv")
    if sys.argv[1:] == ["--write"]:
        path.write_text(table(rows), encoding="utf-8")
    assert path.read_text(encoding="utf-8") == table(rows)
    print("The 212 rows of lines.csv match the construction.")
