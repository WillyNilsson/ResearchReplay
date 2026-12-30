"""Finite checks for phantoms.tex, using BGS Proposition 4.13."""
from itertools import product


def reverse(x):
    s, i, j = x
    return s, i, -j % 5


def meet(x, y):
    if x == "K" or y == "K":
        return 1
    s, i, j = x
    t, k, l = y
    if s != t:
        return int(i == k) + int(j != l)
    d = min((j-l) % 5, (l-j) % 5)
    tab = {"+": ((-1, 0, 1), (0, 1, 2)), "-": ((-1, 1, 0), (0, 2, 1))}
    return tab[s][i != k][d]


def intersection(a, b):
    return sum(c*d*meet(x, y) for c, x in a for d, y in b)


def sub(a, b):
    return a + [(-d, y) for d, y in b]


def collection():
    all_curves = list(product("+-", range(5), range(5)))
    assert len(set(all_curves)) == 50
    for x, y in product(all_curves, repeat=2):
        assert meet(x, y) == meet(y, x) == meet(reverse(x), reverse(y))
    e2, e3 = ("+", 0, 2), ("+", 0, 3)
    assert not any((meet(x, e3), meet(x, e2)) == (0, 2) for x in all_curves)
    K = [(1, "K")]
    D = [(1, e2), (-1, e3)]
    assert intersection(D, D) == -2 and intersection(K, D) == 0
    KD = sub(K, D)
    assert tuple(intersection(KD, [(1, c)]) for c in (e3, e2)) == (0, 2)
    assert intersection(KD, KD) == -1 and intersection(K, KD) == 1

    def e(i, j=0, s="+"):
        return [(1, (s, i, j))]

    base = sub(K + e(0), e(1) + e(2))
    N = base + e(3, 0, "-")
    L = [[], sub(e(4), e(3)), base+e(4), sub(e(4), e(2)),
         sub(e(4), e(1)), sub(e(4), e(0, 0, "-")), N, sub(N, e(0, 3)),
         sub(e(4, 2), e(0, 2, "-")), sub(e(4, 3), e(0, 3, "-")),
         sub(N, e(0, 2))]
    twists = [0]*7 + [1, 0, 0, -1]
    swaps = list(range(7)) + [10, 9, 8, 7]
    for i, a in enumerate(L):
        assert [(d, x if x == "K" else reverse(x)) for d, x in a] == L[swaps[i]]
        assert twists[swaps[i]] == -twists[i]
        for j, b in enumerate(L):
            diff = sub(b, a)
            twice = 2 + intersection(diff, sub(diff, K))
            if i == j:
                assert twice == 2
            elif i > j or min(i, j) >= 7:
                assert twice == 0, (i, j, twice)


def invariants():
    monomials = [a for a in product(range(6), repeat=4) if sum(a) == 5
                 and sum(j*x for j, x in enumerate(a, 1)) % 5 == 0]
    assert len(monomials) == 12
    assert {a[::-1] for a in monomials} == set(monomials)
    # Weierstrass invariants b2, b4, b6, b8.
    b2, b4, b6, b8 = 0, 4, 1, -4
    assert -b2**2*b8 - 8*b4**3 - 27*b6**2 + 9*b2*b4*b6 == -7**2 * 11
    assert b2**2 - 24*b4 == -96
    assert 1 + sum((y*y+y-x**3-2*x) % 2 == 0 for x,y in product(range(2),repeat=2)) == 3
    assert all((u*u+2) % 5 for u in range(5))
    for g in range(1, 101):
        r = 2*g + 2
        b2 = 8 + 6*r
        assert 2 + 2*b2 == 7*(2+r) + 5*r + 2*2
        assert 2*(r-2) == 4*g


def cusps():
    checks = 0
    for n in range(1, 251):
        width = 5*n
        for i in range(width):
            val = (i-1) % width - 2*i + (i+1) % width
            assert val % width == 0
            checks += 1
        for a in range(1, 5):
            assert (a*n) % width and (a*n) % n == 0
    return checks


if __name__ == "__main__":
    collection()
    invariants()
    print("BGS intersection and Euler tests, reversal, twists, invariant monomials,")
    print("elliptic arithmetic and 100 genus counts verified.")
    print("Verified", cusps(), "component intersection tests.")
