#!/usr/bin/env python3
"""Independent arithmetic checks of Section 8, using only Python 3.10+.

This checks the numerical choice of m in finite examples. It does not check the
existence of surfaces, stability conditions, or the proofs in the paper.
"""
from math import gcd, isqrt, prod

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def prime_numbers():
    p = 3
    while True:
        if all(p % i for i in range(3, isqrt(p) + 1, 2)):
            yield p
        p += 2


def nonsquare(n):
    return isqrt(n)**2 != n


def obstruction(j):
    """First odd prime such that -j has no square root modulo p."""
    for p in prime_numbers():
        if pow(-j, (p-1)//2, p) == p-1:
            assert all((a*a+j) % p for a in range(p))
            return p


def choose_m(b, ds):
    witnesses = {j: obstruction(j) for j in range(1, 4*b*b*max(ds)+1)}
    m = prod(set(witnesses.values()))
    if any(not nonsquare(m*d) for d in ds):
        m *= next(p for p in prime_numbers() if gcd(p, m*prod(ds)) == 1)
    assert all(nonsquare(m*d) for d in ds)
    assert all(m % p == 0 for p in witnesses.values())
    return m, witnesses


def pell(n):
    """Continued fraction of sqrt(n), yielding A,B with A^2 - n B^2 = 1."""
    root = isqrt(n)
    assert root * root < n
    a, d, x = root, 1, 0
    p0, p1, q0, q1 = 0, 1, 1, 0
    while True:
        p0, p1 = p1, a*p1+p0
        q0, q1 = q1, a*q1+q0
        if p1*p1 - n*q1*q1 == 1:
            assert p1 > 1 and q1 > 0
            return p1, q1
        x = d*a-x
        assert (n-x*x) % d == 0
        d = (n-x*x)//d
        a = (root+x)//d


def check_axis(b, D, m, witnesses):
    """Test the root exclusion by a second, bounded direct search.

    For fixed r, positive j=4 b^2 D m r^2 - z^2 <= 4 b^2 D could occur
    only if the largest square at most 4 b^2 D m r^2 lies in that range.
    """
    for j in range(1, 4*b*b*D+1):
        p = witnesses[j]
        assert all((4*b*b*D*m*r*r - z*z - j) % p
                   for r in range(p) for z in range(p))
    for r in range(1, 1001):
        a = 4*b*b*D*m*r*r
        assert a - isqrt(a)**2 > 4*b*b*D
    A, B = pell(m*D)
    # Columns (A, DB), (mB, A) preserve diag(2D,-2m).
    assert D*A*A - m*(D*B)**2 == D
    assert D*(m*B)**2 - m*A*A == -m
    assert D*A*m*B - m*D*B*A == 0
    return A, B


if __name__ == "__main__":
    total = 0
    for b in (1, 2, 3, 5):
        for d in range(1, 9):
            ds = (d, d+1)
            m, ps = choose_m(b, ds)
            solutions = [check_axis(b, D, m, ps) for D in ds]
            if b == d == 1:
                assert m == 2145
                print("b=1 and D=1,2. Common m =", m)
                print("Witnesses in order:", list(ps.values()))
                print("Pell solutions:", solutions)
            total += len(ds)
    print(total, "axis choices,", 1000*total, "positive ranks and all residue tests passed.")
