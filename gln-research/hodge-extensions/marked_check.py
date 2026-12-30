"""Rational rank checks for marked.tex and matching traces for rank321.tex."""
from fractions import Fraction
from itertools import permutations, product


def rank(rows):
    a = [list(map(Fraction, r)) for r in rows]
    pivots = 0
    for col in range(len(a[0])):
        idx = next((i for i in range(pivots, len(a)) if a[i][col]), None)
        if idx is None:
            continue
        a[idx], a[pivots] = a[pivots], a[idx]
        v = a[pivots][col]
        a[pivots] = [x / v for x in a[pivots]]
        for k in range(pivots + 1, len(a)):
            t = a[k][col]
            a[k] = [x - t * y for x, y in zip(a[k], a[pivots])]
        pivots += 1
        if pivots == len(a):
            break
    return pivots


def table(rows, perm):
    return [[int(p[i] == t) for t in range(rows) for i in range(3)] for p in perm]


def check_columns():
    full = sorted(permutations(range(3)))
    cyclic = [tuple((i + t) % 3 for i in range(3)) for t in range(3)]
    for k, group in [(1, cyclic), (1, full), (2, full), (3, full)]:
        a = table(k, group)
        d = [[x-y for x, y in zip(r, a[0])] for r in a]
        dim = 3*k - rank(d)
        print("Rows", k, "group order", len(group), "constant-sum dimension", dim)
        assert dim == (k if k < 3 else 5)
    a = table(3, full)
    potentials = [[int(v[j] == t) for v in product(range(3), repeat=2)]
                  for j in (0, 1) for t in range(3)]
    assert rank(potentials) == 5
    assert all(sum(x*y for x, y in zip(row, p)) == 1
               for p in potentials for row in a)
    assert rank(potentials[:3]+[potentials[3]]) == 4


def check_excess():
    for r, sign in product((2, 3), (-1, 1)):
        xs = [4 - 2*r, 0, sign * 2*r]
        assert rank([xs[j:] + xs[:j] for j in range(3)]) == 3
    # Positive and negative exterior projectors have four trace terms.
    # A matching is a permutation of two slots in each factor.
    for n in range(1, 33):
        dims = []
        for factors in (1, 2):
            tr = 0
            for p, q in product((0, 1), repeat=2):
                count = sum(all((m ^ p ^ q) == m for m in choices)
                            for choices in product((0, 1), repeat=factors))
                tr += (-1)**(p+q) * count * n**(4-p-q)
            assert tr % 4 == 0
            dims.append(tr//4)
        assert 3*(dims[1]-dims[0]) == 3*n*n*(n*n+1)//2
    print("All 4 central-weight tests pass. Exterior matching traces agree for n=1..32.")


if __name__ == "__main__":
    check_columns()
    check_excess()

