"""Exact linear tests on a two-chart transition 1+B. B is an off-diagonal
rectangular block. Its terms are c*t^e/(u^a*v^b) at row i, column j.
All other blocks of B are zero. Tests finite examples only.
"""
from itertools import product
from math import comb
from random import Random


def tuples(s, n):
    return [v for v in product(range(n), repeat=s) if sum(v) < n]


def basis(cols, p):
    piv = {}
    for raw in cols:
        col = dict(raw)
        while col:
            k = min(col)
            if k not in piv:
                inv = pow(col[k], -1, p)
                piv[k] = {i: (a*inv) % p for i, a in col.items()}
                break
            c = col[k]
            for i, y in piv[k].items():
                a = (col.get(i, 0) - c*y) % p
                if a:
                    col[i] = a
                else:
                    col.pop(i, None)
    return list(piv.values())


def defect(p, s, n, rows, cols, terms, dual=False, level=1):
    """Project the kernel of the actual negative-negative coefficient map
    to special sections. The rank lost in its first layer is the colength.
    """
    if dual:
        terms = [(j, i, e, a, b, -c) for i, j, e, a, b, c in terms]
        rows, cols = cols, rows
    amax = max(a for _, _, _, a, _, _ in terms)
    bmax = max(b for _, _, _, _, b, _ in terms)
    positive, special = [], []
    for h in tuples(s, n):
        for j, x, y in product(range(cols), range(amax), range(bmax)):
            col = {}
            for i, k, e, a, b, c in terms:
                assert 0 <= i < rows and 0 <= k < cols and len(e) == s and sum(e) > 0
                deg = sum(e) + sum(h)
                if k != j or a <= x or b <= y or deg >= n:
                    continue
                key = (deg, tuple(u+v for u, v in zip(h, e)), i, a-x, b-y)
                col[key] = (col.get(key, 0) + c) % p
            if col:
                (positive if sum(h) >= level else special).append({k: v for k, v in col.items() if v})
    ranks = basis(positive + special, p)
    # Pivots supported in the final layer give obstructions from actual
    # solutions through the preceding level.
    top = sum(1 for v in ranks if min(v)[0] == n-1)
    return len(ranks) - len(basis(positive, p)), top

def examples():
    # Rectangular coefficient maps against both the original and the dual.
    rng = Random(260123)
    cases = 0
    for p, s, rows, cols in product((2, 3, 5), (1, 2), (1, 2), (1, 2, 3)):
        for _ in range(3):
            terms = [(rng.randrange(rows), rng.randrange(cols),
                      rng.choice(tuples(s, 4)[1:]), rng.randint(1, 3),
                      rng.randint(1, 3), rng.randint(1, p-1)) for _ in range(7)]
            old = (0, 0)
            for n in range(1, 7):
                x, a = defect(p, s, n, rows, cols, terms)
                y, b = defect(p, s, n, rows, cols, terms, dual=True)
                assert x >= old[0] and y >= old[1]
                old = (x, y)
                if s == 1:
                    assert x == y == a == b
                size = comb(n+s-2, s-1)
                assert a <= size*y and b <= size*x
                cases += 1
    print(cases, "paired coefficient calculations passed in characteristics 2, 3, 5.")
    print("Every one-parameter comparison has exact dual lengths.")
    print("Every two-parameter comparison satisfies both graded bounds.")


def delay():
    count = 0
    for s, r in product(range(1, 5), range(1, 4)):
        terms = [(0, 0, (r,)+(0,)*(s-1), 1, 1, 1)]
        for n in range(1, 9):
            x, d = defect(2, s, n, 1, 1, terms)
            assert x == int(n > r)
            assert d == (comb(n-r+s-2, s-1) if n > r else 0)
            for a in range(1, n+1):
                lost, _ = defect(2, s, n, 1, 1, terms, level=a)
                visible = min(a, max(n-r, 0))
                assert lost == comb(s+visible-1, s)
                assert (lost == comb(s+a-1, s)) == (n >= a+r)
                count += 1
    print(count, "reduction maps checked, with delay 1 to 3 and base dimension 1 to 4.")
    for s in range(1, 5):
        terms = [(0, 0, (1,)+(0,)*(s-1), 1, 1, 1)]
        lengths = [defect(2, s, i+1, 1, 1, terms)[1] for i in range(1, 8)]
        print("Base dimension", s, "successive cokernel lengths", lengths)


if __name__ == "__main__":
    examples()
    delay()
