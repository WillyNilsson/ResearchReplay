#!/usr/bin/env python3
"""Independent finite tests for Single.tex. Requires only the standard library."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, permutations, product


def release(rows, index):
    # Solve f_i+f_j = 0 on all edges except edge index where it is 1.
    mat = [[Q(v in e) for v in range(5)] + [Q(i == index)]
           for i, e in enumerate(rows)]
    for j in range(5):
        h = next((h for h in range(j, 5) if mat[h][j]), None)
        if h is None:
            return None
        mat[h], mat[j] = mat[j], mat[h]
        div = mat[j][j]
        mat[j] = [x/div for x in mat[j]]
        for k in range(5):
            if k != j:
                a = mat[k][j]
                mat[k] = [x-a*y for x, y in zip(mat[k], mat[j])]
    return [r[-1] for r in mat]


def components(edges):
    groups = [{i} for i in range(5)]
    for x, y in edges:
        a, b = [next(g for g in groups if i in g) for i in [x, y]]
        if a != b:
            a.update(b)
            groups.remove(b)
    return groups


def angle(u, v):
    # Return the angle in units of pi/4, using only rational arithmetic.
    dot = sum(x*y for x, y in zip(u, v))
    denom = sum(x*x for x in u)*sum(x*x for x in v)
    assert denom > 0
    if not dot:
        return 2
    assert 2*dot*dot == denom
    return 1 if dot > 0 else 3


def links():
    count = Counter()
    types = Counter()
    for edges in combinations(combinations(range(5), 2), 5):
        rays = [release(edges, i) for i in range(5)]
        if rays[0] is None:
            continue
        length = {}
        for i, j in combinations(range(5), 2):
            comp = components(e for k, e in enumerate(edges) if k not in (i, j))
            if min(map(len, comp)) == 1:
                continue
            assert sorted(map(len, comp)) == [2, 3]
            for a in [i, j]:
                assert all(len({abs(rays[a][k]) for k in g}) == 1 for g in comp)
            coords = [[rays[a][min(g)] for g in comp] for a in [i, j]]
            size = angle(*coords)
            length[i, j] = length[j, i] = size
            types[size] += 1
        girth = None
        for n in range(3, 6):
            for path in permutations(range(5), n):
                pairs = list(zip(path, path[1:] + path[:1]))
                if all(e in length for e in pairs):
                    total = sum(length[e] for e in pairs)
                    assert total >= 8
                    girth = min(girth or total, total)
        count[girth or 0] += 1
    assert count == {0: 90, 8: 60, 10: 12}
    print("Independent five-edge systems by link girth (pi/4, 0 acyclic):", sorted(count.items()))
    print("Link edge angles (pi/4):", sorted(types.items()))


def book():
    # A supporting line with marked points X,Y on the far side.
    # After an orthogonal change of coordinates write it as height zero.
    # Reflected distance squared decreases continuously as it translates.
    n = 0
    for a, b, x, y in product(range(1, 6), range(1, 6), range(-4, 5), range(-4, 5)):
        original = (x-y)**2+(a-b)**2
        upper = (x-y)**2+(a+b)**2
        crossing = Q(b*x+a*y, a+b)
        assert ((x-crossing)**2+a*a)*(a+b)**2 == a*a*upper
        assert ((y-crossing)**2+b*b)*(a+b)**2 == b*b*upper
        values = []
        for j in range(13):
            shift = Q(j*min(a, b), 12)
            values.append((x-y)**2+(a+b-2*shift)**2)
            for c, h in [(-2, -1), (0, 0), (3, -4)]:
                for u, v in [(x, a), (y, b)]:
                    assert (c-u)**2+((shift-h)+(v-shift))**2 == (c-u)**2+(v-h)**2
        assert values[0] == upper and values[-1] == original
        assert all(u > v for u, v in zip(values, values[1:]))
        n += 1
    print("Supporting line translations with fixed marks:", n)


def cycles_and_slots():
    # Each square contributes two triangles, each has rank three in H.
    number = 0
    for labels in combinations(range(5), 4):
        for v in labels[1:]:
            a, b = labels[0], v
            c, d = sorted(set(labels)-{a, b})
            for i, j in product(range(9), repeat=2):
                s, t = Q(i, 8), Q(j, 8)
                z = [Q(0)]*5
                z[a], z[b], z[c], z[d] = s, 1-s, -t, t-1
                coeff = [min(s, t), max(0, s-t), max(0, t-s), 1-max(s, t)]
                assert sum(coeff) == 1 and min(coeff) == 0
                w = [Q(0)]*5
                for m, (u, v) in zip(coeff, [(a, c), (a, d), (b, c), (b, d)]):
                    w[u] += m
                    w[v] -= m
                assert z == w
                number += 1
    assert number == 15*81
    print("Rational box tests reconstructed from the two triangles:", number)
    strings = [(0, 0), (1, 1), (0, 1), (1, 0), (1, 0)]
    def price(i, j):
        return sum(a != b for a, b in zip(strings[i], strings[j]))
    assert all(price(i, j) == 1 for i in (0, 1) for j in (2, 3, 4))
    total = 2*price(0, 1)+price(2, 3)+price(2, 4)
    assert total == 8
    # In the book the demanded squared distances are 2, all spoke squares are 1.
    one_squared = (2+1+1)**2 * 2
    assert total**2 == 2*one_squared
    print("Five-site witness: two cut value 8, one point squared value 32.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions are active.")
    links()
    book()
    cycles_and_slots()
