"""Finite model for the nonnormal cubic example in quintics.tex.

The direct product of S3 and the units modulo five acts on labels for
E=Q(zeta_5,theta), theta^3-4 theta+1=0. Test actual bidegrees at every
conjugate without using the additive-matrix criterion. No geometric or
cycle-algebraicity conclusion is checked by this program.
"""
from collections import Counter
from itertools import permutations, product
from math import isqrt

P = tuple(permutations(range(3)))
LINES = tuple(product(range(1, 5), range(3)))
ALL = ((0, 0),) + LINES


def hol(k, j, row):
    return (0, 0, j == row, j != row, 1)[k]


def test(rows, labels, hypersurface):
    for b in range(1, 5):
        ks = [b*k % 5 for k, _ in labels]
        target = sum(ks) if hypersurface else 5*len(rows)//2
        for perm in P:
            first = sum(hol(k, perm[j], r)
                        for k, (_, j), r in zip(ks, labels, rows))
            if 5*first != target:
                return False
    return True


def primitive(rows):
    counts, exceptions = Counter(), []
    for labels in product(ALL, repeat=len(rows)):
        if sum(k for k, _ in labels) % 5 or not test(rows, labels, True):
            continue
        h = sum(k != 0 for k, _ in labels)
        counts[h] += 4**(len(rows)-h)
        if h == 4 and len(set(rows)) == 3:
            exceptions.append(labels)
    return counts, exceptions


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    discr = 4*4**3-27
    assert discr == 229 and isqrt(discr)**2 != discr and discr % 5
    assert all(t**3-4*t+1 for t in (1, -1))
    print("Cubic has no rational root and discriminant", discr)
    for rows in [(0, 1, 2), (0, 0, 1), (0, 0, 0), (0, 0, 1, 2)]:
        counts, exceptional = primitive(rows)
        print("Types", tuple(x+1 for x in rows), "by active count",
              dict(counts), "total", sum(counts.values()))
    assert counts == {0: 256, 2: 192, 4: 24}
    assert len(exceptional) == 24
    for (a, i), (b, j), (c, k), (d, l) in exceptional:
        assert a == b and c == d == 5-a and k == l and len({i,j,k}) == 3
    wedge = set()
    for labels in product(LINES, repeat=4):
        if labels[0] < labels[1] and test((0,0,1,2), labels, False):
            wedge.add(labels)
    assert wedge == {a for a in exceptional if a[0] < a[1]}
    print("Corresponding H^2 x H^1 x H^1 wedge dimension", len(wedge))
    # No nonzero mixed divisor between two of the three distinct types.
    assert not any(test((i,j), x, False)
                   for i, j in ((0,1),(1,2),(0,2)) for x in product(LINES,repeat=2))
    print("No mixed degree-one pairings between distinct simple types.")


if __name__ == "__main__":
    main()
