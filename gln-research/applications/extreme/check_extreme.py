#!/usr/bin/env python3
"""Independent finite checks for Extreme.tex using the Python standard library."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, product
from math import isqrt


def rank(rows):
    a = [list(map(Q, row)) for row in rows]
    if not a:
        return 0
    m = 0
    for j in range(len(a[0])):
        pivot = next((k for k in range(m, len(a)) if a[k][j]), None)
        if pivot is None:
            continue
        a[m], a[pivot] = a[pivot], a[m]
        for k in range(m+1, len(a)):
            if a[k][j]:
                ratio = a[k][j]/a[m][j]
                a[k] = [x - ratio*y for x, y in zip(a[k], a[m])]
        m += 1
    return m


def graphs():
    """Enumerate possible contact graphs and all their supports, with labels."""
    vertices = set(range(5))
    pairs = [frozenset(e) for e in combinations(vertices, 2)]
    cases = Counter()
    for size in range(4, 11):
        for edges in combinations(pairs, size):
            # A support is disjoint from its own negative pair, leaves a
            # positive label, and meets every other negative pair.
            options = []
            for e in edges:
                options.append([set(s) for k in [1, 2] for s in combinations(vertices-e, k)
                                if all(set(s) & f for f in edges if f != e)])
            for family in product(*options):
                if sum(4-len(s) for s in family) < 9:
                    continue
                degree = sorted(sum(i in e for e in edges) for i in vertices)
                singles = [e for e, s in zip(edges, family) if len(s) == 1]
                if singles:
                    assert len(singles) == 1 and degree == [0, 1, 2, 2, 3]
                    cases["one singleton"] += 1
                elif degree == [2, 2, 2, 2, 2]:
                    cases["five-cycle"] += 1
                elif degree == [0, 2, 2, 3, 3]:
                    cases["missing edge"] += 1
                else:
                    assert degree == [0, 3, 3, 3, 3]
                    cases["complete on four"] += 1
    assert cases == {"one singleton": 60, "five-cycle": 12,
                     "missing edge": 30, "complete on four": 5}
    print("Contact graphs and supports:", dict(sorted(cases.items())))


def dot(u, v):
    return sum(a*b for a, b in zip(u, v))


def mul(B, z):
    return [dot(row, z) for row in B]


def tangent_rank(B, contacts):
    """Compute rank of the support conditions in the perturbation lemma.

    Coordinates are z_i at the four labels other than p. Each specified
    support avoids p, so P(z,.) belongs to the corresponding span exactly
    when all its complementary entries vanish.
    """
    rows = []
    for z, support in contacts:
        normal = mul(B, z)
        assert not dot(normal, z)
        assert all(normal[j] > 0 if j in support else normal[j] == 0 for j in range(4))
        for j in range(4):
            if j in support:
                continue
            row = []
            for i, k in combinations_with_replacement(range(4), 2):
                row.append(z[k] if j == i else z[i] if j == k else 0)
            rows.append(row)
    return rank(rows)


def between(r, i, j):
    z = [0]*4
    z[i], z[j] = -r[j], -r[i]
    return z, set(range(4))-{i, j}


def stars():
    total = 0
    for r in product(range(2, 5), repeat=4):
        B = [[(1 if i == j else -1)*r[i]*r[j] for i in range(4)] for j in range(4)]
        assert rank(B) == 4
        contact = [between(r, i, j) for i, j in combinations(range(4), 2)]
        assert tangent_rank(B, contact) == 9
        # The first two arms share an unmarked unit initial segment.
        B[0][1] = B[1][0] = Q(r[0]**2+r[1]**2-(r[0]+r[1]-2)**2, 2)
        assert rank(B) == 4
        assert tangent_rank(B, contact[1:]) == 8
        total += 1
    print(f"Four-arm stars: {total} rank-nine cases and {total} missing-edge rank-eight controls.")


def wedges():
    total = boundary = 0
    for a, b in product(range(1, 14), repeat=2):
        r0 = isqrt(a*a+b*b)
        if r0*r0 != a*a+b*b:
            continue
        for c, length in product(range(a, a+4), range(1, 5)):
            # p = (0,0), u = (a,b), v = (a,-b), w = (c,0).
            # x is at length 'length' on a new branch at p.
            xyz = [(a, b), (a, -b), (c, 0)]
            r = [r0, r0, c, length]
            B = [[dot(s, t) for t in xyz] + [-r[i]*length] for i, s in enumerate(xyz)]
            B.append([-r[i]*length for i in range(3)] + [length*length])
            assert rank(B) == 4
            contact = [between(r, i, 3) for i in range(3)]
            contact.append(([-c, -c, 2*a, 0], {3}))
            assert tangent_rank(B, contact) == 9
            assert 2*c - 2*a >= 0  # p coordinate in the planar contact
            total += 1
            boundary += c == a
            if c == a:
                # The two shortened sides glue at the same common segment.
                # All four evaluations still vanish and the table changes.
                scale = Q(99, 100)
                side = b*scale
                assert abs(r0-a) < side < r0+a
                cosine = (a*a+side*side-r0*r0)/(2*a*side)
                assert 2*cosine == Q(b, a)*(scale-1/scale) < 0
                C = [row[:] for row in B]
                for i, j, d in [(0, 1, 2*side), (0, 2, side), (1, 2, side)]:
                    C[i][j] = C[j][i] = (r[i]**2+r[j]**2-d**2)/2
                assert C != B
                assert all(dot(z, mul(C, z)) == 0 for z, support in contact)
                assert mul(C, contact[-1][0])[2] != 0
    assert 0 < boundary < total
    print(f"Plane with attached segment: {total} rank-nine cases, {boundary} with w on [u,v].")


def moment_curve():
    count = 0
    grid = [Q(i, 17) for i in range(1, 17)]
    for a, b in combinations(grid, 2):
        z = (a*b, -a-b, 1, -(1-a)*(1-b))
        assert not sum(z) and sum(x < 0 for x in z) == sum(x > 0 for x in z) == 2
        for t in grid:
            x = (1, t, t*t, 0)
            value = -sum((x[i]-x[j])**2*z[i]*z[j] for i, j in combinations(range(4), 2))
            assert value == (t-a)**2*(t-b)**2
            assert (value == 0) == (t in (a, b))
            count += 1
    print(f"Two-point zero pattern: {count} rational evaluations.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use Python without -O so assertions are active.")
    graphs()
    stars()
    wedges()
    moment_curve()
