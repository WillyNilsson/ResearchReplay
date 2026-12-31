#!/usr/bin/env python3
"""Exhaustive small quadratic spaces and exact moment arithmetic for mixed.tex."""
from fractions import Fraction as F
from itertools import product


def quadratic(x):
    return ((x & (x >> 1)) & 0x55555555).bit_count() & 1


def polar(x, y):
    return quadratic(x ^ y) ^ quadratic(x) ^ quadratic(y)


def span(vectors):
    s = {0}
    for v in vectors:
        s |= {u ^ v for u in s}
    return frozenset(s)


def maximal(n):
    w = range(4**n)
    spaces = {frozenset([0])}
    for _ in range(n):
        spaces = {L | {v ^ u for u in L} for L in spaces for v in w
                  if v not in L and not quadratic(v)
                  and all(not polar(u, v) for u in L)}
    return spaces


def ambient_laws():
    for n in range(5):
        Q = 2**n
        singular = [x for x in range(Q*Q) if not quadratic(x)]
        assert len(singular) == Q*(Q+1)//2
        for t in singular:
            orth = sum(not polar(t, x) for x in singular)
            assert F(8*orth, Q*Q) == (4 if t == 0 else 2) + F(4, Q)
        if n:
            c0 = 1 + F(6, Q) + F(8, Q*Q)
            c = F(2, Q) + F(8, Q*Q)
            assert c0 + (3*Q//2 - 1)*c == 2*(c0+(Q//2-1)*c)
            L = [x for x in range(Q*Q) if not x & 0xaaaa]
            for k in range(n+1):
                M = span(1 << (2*i + int(i < k)) for i in range(n))
                h = F(len(set(L) & M), Q)
                pairs = sum(not polar(x, y) for x in L for y in M)
                assert F(pairs, Q*Q) == (1+h)/2
                assert 1+2+2+2*h+F(8*pairs, Q*Q) == 9+6*h
    print("Hyperbolic counts and covariance for ranks 0 through 4")


def pair_moments(C, Q):
    first = int(0 in C) + F(2*len(C), Q)
    ortho = sum(not polar(x, y) for x in C for y in C)
    dep = (1 + F(6*len(C), Q)) if 0 in C else F(2*len(C), Q)
    return first, dep + F(8*ortho, Q*Q)


def cubic_spaces():
    # Coordinates are independent hyperbolic planes. The first is real
    # and the second is the missing plane at 2. Further planes model
    # arbitrary odd-prime unramified lines, singular or nonsingular.
    for n in (2, 3, 4):
        Q = 2**n
        Zs = maximal(n)
        assert len(Zs) == {2: 6, 3: 30, 4: 270}[n]
        real = {0, 1, 2, 3}
        for choices in product((1, 3), repeat=n-2):
            P = all(c == 1 for c in choices)
            U = span(c << (2*i+4) for i, c in enumerate(choices))
            a = sum(1 << (2*i+4) for i,c in enumerate(choices) if c == 3)
            assert all(polar(a, x) == quadratic(x) for x in U)
            Cf = {a ^ x ^ (y << 2) for x in U for y in (0, 1, 2)}
            C = {x ^ y for x in Cf for y in (0, 1, 2)}
            assert len(C)*4 == 9*Q
            T1,T2 = pair_moments(C, Q)
            sums = F(0)
            for i in (1, 2, 3):
                line = {0, i}
                image = {x ^ y for x in Cf for y in ({1, 2} if i == 3 else line)}
                first, second = pair_moments(image, Q)
                first /= 2
                second /= 4
                assert (first, second) == ((2, 6) if P and i != 3 else (F(3, 2), 3))
                sums += second
            U1 = 1+F(2*sum(not quadratic(x) for x in U), Q)
            U2 = (3*T2-7*sums)/6
            assert (U1, T1-2*U1, U2, sums/3, sums-2*U2) == (
                (F(3, 2), F(5, 2), 3, 5, 9) if P else
                (F(5, 4), 2, F(15, 8), 3, F(21, 4)))
            for Z in Zs:
                u = len(Z & U)
                w = len(Z & {x ^ r for x in U for r in real})
                v = []
                for i in (1, 2, 3):
                    value = len(Z & {x ^ r for x in U for r in (0, i)})
                    image = {x ^ r for x in Cf for r in (
                        (1, 2) if i == 3 else (0, i))}
                    assert 2*value == len(Z & image)
                    v.append(value)
                T, J = sum(v), sum(t*t for t in v)
                assert T == 2*u+w == len(Z & C)
                assert J == 2*u*u+w*w == 3*u*w
                assert 6*u*u == 3*T*T-7*J
        print("Rank", n, "maximal singular spaces checked", len(Zs))


def base_change():
    local = [F(1, 3), F(1, 2), F(1, 6)]
    for j, exact in ((1, F(5, 8)), (2, F(15, 32)), (-1, F(2))):
        assert sum(p*F(2)**(-i*j) for i,p in enumerate(local)) == exact
    for m in range(128):
        t = 2**m
        for a in range(m, -1, -2):
            assert 2*(t-1)-F(2, 3)*(t-1)*(t-2) <= m+a <= 2*(t-1)
            assert abs(t*2**a - 1 - 3*(t-1)) <= (t-1)*(t-2)
    print("Quadratic extension inequalities and ramified local factors")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run Python without -O so assertions are active")
    ambient_laws()
    cubic_spaces()
    base_change()
