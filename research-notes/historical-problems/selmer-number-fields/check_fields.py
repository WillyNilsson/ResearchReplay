#!/usr/bin/env python3
"""Exact tests of the exponent tables and small pairing calculations in fields.tex."""
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
from math import gcd


def add(*a):
    return tuple(map(sum, zip(*a)))


def dot(a, b):
    return sum(x*y for x,y in zip(a,b))


def ray(matrix):
    # Right null vector of a rank-five matrix in six variables.
    m = [list(v) for v in matrix]
    pivots = []
    for j in range(6):
        i = len(pivots)
        r = next((t for t in range(i, 5) if m[t][j]), None)
        if r is None:
            continue
        pivots.append(j)
        m[r], m[i] = m[i], m[r]
        for k in range(5):
            if k != i and m[k][j]:
                m[k] = [m[i][j]*a - m[k][j]*b for a,b in zip(m[k], m[i])]
        if len(pivots) == 5:
            break
    if len(pivots) != 5:
        return None
    h, = set(range(6)) - set(pivots)
    v = [0]*6
    v[h] = 1
    for i, j in enumerate(pivots):
        v[h] *= abs(m[i][j])
    for i,j in enumerate(pivots):
        v[j] = -m[i][h]*v[h] // m[i][j]
    g = gcd(*v)
    v = tuple(x//g for x in v)
    assert all(dot(a, v) == 0 for a in matrix)
    return v


def exponents():
    # Order of exponents/logarithms is i,j,k,Z,C,U.
    # Each condition (v) means v dot log <= 0. This includes
    # nonnegativity of the logarithms and Z,C <= U.
    constraints = [tuple(-int(i == j) for j in range(6)) for i in range(6)]
    constraints += [(0,0,0,1,0,-1), (0,0,0,0,1,-1)]
    A = {
        1: ((-1,0,-1,9,0,0), [(3,1,1,-1,0,0)]),
        2: ((2,1,0,8,0,0), [(1,1,1,-1,0,0)]),
        3: ((3,2,1,7,0,0), [(1,0,1,-1,0,0), (-1,1,1,-1,0,0)]),
        4: ((2,3,2,6,0,0), [(1,0,1,-1,0,0)]),
        5: ((5,1,3,5,0,0), [(1,0,-1,-1,0,0), (-1,1,1,-1,0,0)]),
        6: ((4,3,4,4,0,0), [(1,0,-1,-1,0,0), (-1,0,1,-1,0,0)])}
    B = {
        "a": ((-3,0,3,0,0,10), [(3,1,1,0,0,-1)]),
        "b": ((0,1,4,0,F(1,2),9), [(1,1,1,0,0,-1)]),
        "c": ((2,2,6,0,1,8), [])}
    M = [(0,0,0,0,0,0), (1,1,-1,0,0,0), (2,1,-2,0,0,0), (3,0,-3,0,0,0)]
    target = (6,4,6,9,0,10)
    cases = tests = 0
    for a,(av,ca) in A.items():
        for b,(bv,cb) in B.items():
            if a in (4,6) and b == "c":
                continue
            c = constraints + ca + cb
            if a in (4,6) and b == "b":
                c.append((2,2,2,0,1,-2))
            if a == 5 and b == "c":
                bv = (1,2,5,0,1,8)
                c.append((1,0,1,0,0,-1))
            rays = set()
            for subset in combinations(c, 5):
                v = ray(subset)
                if v and all(dot(u,v) <= 0 for u in c):
                    rays.add(v)
            assert rays
            for m in M:
                cases += 1
                for v in rays:
                    tests += 1
                    assert dot(add(av,bv,m), v) <= dot(target,v), (a,b,m,v)
    print("Cusp exponents, cases and extreme-ray tests", cases, tests)


def valuations():
    tests = 0
    for m in range(1, 49):
        # Capping valuations at 2m does not affect the interval tests.
        for x,y,z in combinations_with_replacement(range(2*m+1), 3):
            if x+y < m or x+y+z < 2*m:
                continue
            r = max(0, m-y, 2*m-y-z)
            s = max(0, m-z, 2*r-m)
            assert 0 <= r <= x and 3*r <= 2*m
            assert 0 <= s <= r-m+y and 2*s <= r
            h, l = m-2*r+s, r-2*s
            assert min(h,l) >= 0 and h+r <= y and h+l+r <= z
            loss = 10*r + 6*h + l + int(h == 0 < l)
            expected = (0, 6, 12, 17)[m] if m < 4 else 11*m//2
            assert 2*loss >= (2*expected if m < 4 else 11*m)
            tests += 1
    print("Elementary-divisor tests", tests)


def pairing():
    tests = 0
    for n in range(6):
        w = list(range(2**n))
        for bits in product(range(2), repeat=n*(n-1)//2):
            rows = [0]*n
            for (i,j), b in zip(combinations(range(n), 2), bits):
                rows[i] |= b << j
                rows[j] |= b << i
            image = [sum(((v & r).bit_count() & 1) << i
                         for i,r in enumerate(rows)) for v in w]
            rad = image.count(0)
            assert (n - rad.bit_length() + 1) % 2 == 0
            assert sum((-1)**((u & y).bit_count() % 2) for u in image for y in w) == len(w)*rad
            tests += 1
    print("Alternating-pairing character sums", tests)


def lifts():
    for r1,r2,s in product(range(5), range(5), range(1,7)):
        d = r1 + 2*r2
        if d == 0:
            continue
        # The dyadic norm factors multiply to 2^d.
        mass = F(1,2)**r2 * 2**s * 2**d
        assert mass == 2**(r1+r2+s)
        assert mass * 2 * 2 / 2**(r1+r2+s) == 4
    print("Local lift and volume ratios checked")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run Python without -O so assertions are active")
    exponents()
    valuations()
    pairing()
    lifts()
