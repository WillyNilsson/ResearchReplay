#!/usr/bin/env python3
"""Small exact checks for moment.tex. These do not prove any asymptotic."""
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import comb


def masses():
    for p in (5, 7, 11, 13):
        cubics = {}
        for a, b in product(range(p), repeat=2):
            if (4 * a**3 + 27 * b**2) % p == 0:
                continue
            n = sum((x**3 + a*x + b) % p == 0 for x in range(p))
            cubics.setdefault(n, []).append((a, b))
        assert set(cubics) == {0, 1, 3}
        assert len(cubics[0]) == (p*p - 1) // 3
        assert len(cubics[3]) == (p - 1) * (p - 2) // 6
        print(f"p = {p}, (A,B) for the four-prime test",
              cubics[0][:1], cubics[3][:2])
        if p == 5:
            s = [Q(1)] * len(cubics[0]) + [Q(1, 4)] * len(cubics[3])
            avg = sum(s) / len(s)
            sq = sum(x*x for x in s) / len(s)
            assert (avg, sq) == (Q(17, 20), Q(13, 16))
            assert 1 + 6*avg + 8*sq == Q(63, 5)
            assert 1 + 6*avg + 8*avg**2 == Q(297, 25)
    avg = lower = Q(0)
    for j in range(5):
        prob = Q(comb(4, j) * 2**j, 81)
        s = Q(1, 4**j)
        first = 1 + 2*s
        # The two supporting lines come from consecutive powers of two.
        lower += prob * max(3*first - 2, 6*first - 8)
        avg += prob * s
    bound = 1 + 6*avg + 8*avg**2
    assert (avg, lower, bound, lower-bound) == (
        Q(1, 16), Q(305, 216), Q(45, 32), Q(5, 864))
    print("Four-prime lower bound, comparison and difference", lower, bound, lower-bound)


def lines():
    # Build every residue matrix of rank at most one from projective lines.
    for p in (3, 5, 7, 11):
        reps = [z for z in product(range(p), repeat=4)
                if next((x for x in z if x), 0) == 1]
        assert len(reps) == 1 + p + p**2 + p**3
        iso = [z for z in reps if sum(x*y for x, y in zip(z, z[::-1])) % p == 0]
        assert len(iso) == (p + 1)**2
        mats = {tuple(t*z[i]*z[j] % p for i in range(4) for j in range(i, 4))
                for z in reps for t in range(p)}
        assert len(mats) == p**4
        print(f"p = {p}, lines, isotropic, rank <= 1", len(reps), len(iso), len(mats))


def planes():
    # L = x-space. U shares all x-coordinates but the last one.
    # Check every refinement zero on L and every maximal singular Z.
    for n in (1, 2):
        k = 1 << n
        ambient = set(range(k*k))
        L = set(range(k))
        L0 = set(range(k//2))
        perp = {z for z in ambient if (z // k) % (k//2) == 0}
        cases = 0
        for a in range(k):
            sing = {z for z in ambient
                    if (((z % k) ^ a) & (z // k)).bit_count() % 2 == 0}
            for basis in combinations(sing - {0}, n):
                Z = {0}
                for v in basis:
                    Z |= {z ^ v for z in Z}
                if len(Z) != k or not Z <= sing:
                    continue
                chosen = {(z ^ v) for z in Z & perp for v in L0}
                assert len(chosen) == k and chosen <= sing
                assert len((Z & chosen) - L0) == len(Z & L0)
                assert 2*len((Z & chosen) - L0) >= len(Z & L)
                cases += 1
        assert cases
        print(f"Local space of dimension {2*n}, cases with generating sets", cases)


def det(m):
    s = 0
    for p in permutations(range(len(m))):
        term = 1
        for i, j in enumerate(p):
            term *= m[i][j] * (-1)**sum(h > j for h in p[:i])
        s += term
    return s


def trace_case(a, b, c, d, e, k):
    # Polynomial quotient in the power basis, constant coefficient first.
    g = (k**4*a**3*e, k**3*a*a*d, k*k*a*c, k*b, 1)

    def mul(x, y):
        r = [Q(0)]*7
        for i, s in enumerate(x):
            for j, t in enumerate(y):
                r[i+j] += s*t
        for i in (6, 5, 4):
            for j in range(4):
                r[i+j-4] -= r[i]*g[j]
        return r[:4]

    v = [(a, 0, 0, 0), (0, 1, 0, 0), (0, k*b, 1, 0),
         (0, k*k*c, Q(k*b, a), Q(1, a))]
    A = [[mul(x, y)[3] for y in v] for x in v]
    B = [[-mul(mul(x, v[1]), y)[3] for y in v] for x in v]
    assert det(A) == 1 and A[0][:2] == A[1][:2] == [0, 0]
    assert all(t.denominator == 1 for m in (A, B) for row in m for t in row)
    for t in range(-2, 3):  # Equality of degree-four polynomials.
        assert det([[t*u+v for u, v in zip(l, r)] for l, r in zip(A, B)]) == sum(
            y*t**i for i, y in enumerate(g))
    for n in (2, 3, 4):
        for I, J in product(combinations(range(4), n), repeat=2):
            assert det([[B[i][j] for j in J] for i in I]) % a**(n-1) == 0


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run Python without -O so assertions are active")
    masses()
    lines()
    planes()
    tests = list(product((-6, -1, 5, 9, 25), (-2, 3), (0, 1), (-3, 2),
                         (0, 4), (1, 6)))
    for test in tests:
        trace_case(*test)
    print("Trace lattices and minors checked", len(tests))
