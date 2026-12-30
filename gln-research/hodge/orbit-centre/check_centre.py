#!/usr/bin/env python3
"""Integer checks for the five lines and for the two trace counts.

Python 3.10+ standard library. Run without -O. These are arithmetic checks,
conditional on the geometry and derived-category arguments in centre.tex.
"""
from functools import cache
from itertools import combinations, product
from math import comb

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

lines = [(0, 0, 0), (-1, 0, 1), (0, -1, 2), (-1, -1, 3), (-2, 1, 4)]
I = range(4)
M = 4


@cache
def cohom(i, j, m):
    """h^p(E_i^* E_j K^m), p=0,1,2. Index 4 denotes M."""
    a, b, t = lines[i]
    x, y, u = lines[j]
    x, y = x - a + 2*m, y - b + 2*m
    if u == t:
        assert i == j
        if m <= 0:
            return (int(m == 0), 0, 0 if m == 0 else (1-2*m)**2)
        return (0 if m == 1 else (2*m-1)**2, 0, int(m == 1))
    h = [0, 0, 0]
    h[int(x < 1)+int(y < 1)] = abs((x-1)*(y-1))
    return tuple(h)


def d(i, j, a):
    """Allowed directed link i -> j with gap a."""
    if a == 0 and i >= j:
        return 0
    return cohom(i, j, -a)[2]


def check_lines():
    for i, j in combinations(I, 2):
        assert cohom(j, i, 0) == (0, 0, 0)
    assert [d(i, j, 0) for i, j in combinations(I, 2)] == [2, 2, 4, 0, 2, 2]
    left = [cohom(i, M, 0)[1] for i in I]
    right = [cohom(M, i, 0)[1] for i in I]
    assert left == [0, 0, 3, 2] and right == [2, 0, 3, 0]
    for i in I:
        assert cohom(i, M, 0) == (0, left[i], 0)
        assert cohom(M, i, 0) == (0, right[i], 0)
    for a in range(101):
        for i, j in product(I, repeat=2):
            x, y, _ = lines[i]
            u, v, _ = lines[j]
            assert d(i, j, a) == (1+2*a+x-u)*(1+2*a+y-v) - int(i == j and a == 0)
            if a or i < j:
                assert cohom(i, j, -a)[:2] == (0, 0)
        if a >= 1:
            for i in I:
                assert cohom(i, M, -a)[:2] == (0, 0)
                assert cohom(i, M, a+1)[1:] == (0, 0)
        if a >= 2:
            for i, j in product(range(5), repeat=2):
                assert cohom(i, j, a)[1:] == (0, 0)
            centre = sum(left[i]*right[j]*cohom(i, j, a)[0]
                         for i, j in product(I, repeat=2))
            assert centre == (10*a - 3)**2


def formula(n):
    num = 2*n*(32*n**5+160*n**4+280*n**3+80*n*n-57*n-15)
    assert num % (15*n) == 0
    dim = num//15
    inv = dim//n - (2*(n+1)**2 if n % 2 == 0 else 0)
    return dim, inv


def orbit_count(n):
    """Enumerate unordered pairs, with multiplicities, modulo cyclic shift.

    At a half-turn fixed pair, each suspended link has odd degree. The
    invariant subspace of the two-link coefficient is its exterior square.
    """
    pairs = set(combinations(product(range(n), I), 2))
    dim = inv = 0
    while pairs:
        (x, i), (y, j) = next(iter(pairs))
        a = y - x
        u, v = d(i, j, a), d(j, i, n-a)
        orbit = {tuple(sorted((((x+s) % n, i), ((y+s) % n, j)))) for s in range(n)}
        assert orbit <= pairs
        pairs.difference_update(orbit)
        dim += len(orbit)*u*v
        if len(orbit) == n:
            inv += u*v
        else:
            assert 2*len(orbit) == n and i == j and 2*a == n and u == v
            inv += comb(u, 2)
    return dim, inv


if __name__ == "__main__":
    check_lines()
    for N in range(1, 101):
        raw = sum(d(i, j, a)*d(j, i, N-a)
                  for i, j, a in product(I, I, range(N+1)))
        assert N*raw == 2*formula(N)[0]
        if N <= 32:
            assert orbit_count(N) == formula(N)
    print("Five-line dimensions through gap or weight 100 verified.")
    print("Trace polynomial through N=100 and cyclic orbits through N=32 verified.")
    print("First seven (source, invariant) dimensions:", [formula(n) for n in range(1, 8)])
