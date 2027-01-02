#!/usr/bin/env python3
"""Finite tests for descent.tex. Python standard library only.

This program tests ring, group, matrix and discriminant calculations.
It does not prove a global image, descent, or cohomology theorem.
"""
from functools import lru_cache
from math import isqrt
from itertools import product


def check(ok, *data):
    if not ok:
        raise AssertionError(data)


def conjugate(z, q):
    x, y = z
    return (x-y) % q, -y % q


def mul(z, w, q):
    x, y = z
    a, b = w
    return (x*a-y*b) % q, (y*a+x*b-y*b) % q


def norm(z, q):
    x, y = z
    return (x*x-x*y+y*y) % q


def ratio(z, q):
    # z/conj(z) = z^2/N(z)
    return mul(mul(z, z, q), (pow(norm(z, q), -1, q), 0), q)


def red(z, q):
    return z[0] % q, z[1] % q


def power(z, m, q):
    out = (1, 0)
    while m:
        if m % 2:
            out = mul(out, z, q)
        z = mul(z, z, q)
        m //= 2
    return out


def cyclic(z, q):
    out = set()
    x = (1, 0)
    while x not in out:
        out.add(x)
        x = mul(x, z, q)
    check(x == (1, 0))
    return frozenset(out)


def subgroups(V, q):
    trivial = frozenset({(1, 0)})
    sub = {trivial}
    queue = [trivial]
    cyclics = {cyclic(z, q) for z in V}
    while queue:
        H = queue.pop()
        for K in cyclics:
            if K <= H:
                continue
            L = frozenset(mul(h, k, q) for h in H for k in K)
            if L not in sub:
                check(L <= V, q, V)
                sub.add(L)
                queue.append(L)
    return sub


@lru_cache(None)
def ring(a, n):
    q = 2**n
    step = 2**max(0, n-a)
    return frozenset(product(range(q), range(0, q, step)))


@lru_cache(None)
def units(a, n):
    return frozenset(z for z in ring(a, n) if norm(z, 2**n) % 2)


@lru_cache(None)
def coboundaries(a, n):
    return frozenset(ratio(z, 2**n) for z in units(a, n))


def signset(q):
    return {(1, 0), (q-1, 0)}


def test_group():
    groups = ratios = 0
    for m in range(1, 9):
        q = 2**m
        u = ratio((1, 4), q)
        for a in range(1, m+1):
            W = {z for z in units(a, m) if norm(z, q) == 1}
            V = {z for z in W if red(z, 2) == (1, 0)}
            check(len(V) == 2**min(m-1, a+2), a, m)
            t = min(max(m-2, 0), a+1)
            gen = power(u, 2**max(m-a-3, 0), q)
            H = cyclic(gen, q)
            check(len(H) == 2**t, a, m, H)
            check(V == {mul(z, w, q) for z in H for w in signset(q)}, a, m)
            small = 2**(m-a)
            expect = {z for z in W if red(z, small) == red((1, 0), small)}
            check(coboundaries(a, m) == expect, a, m)
            ratios += len(W)
            groups += 1
    print("Norm-one groups", groups, "individual reflection tests", ratios)


def test_twists():
    # Exhaust every subgroup and every ratio. Work with sign tests
    # at each level, via the actual enumerated changes of basis there.
    total = exceptional = sharp = 0
    for m in range(1, 7):
        q = 2**m
        for a in range(1, m+1):
            W = {z for z in units(a, m) if norm(z, q) == 1}
            V = {z for z in W if red(z, 2) == (1, 0)}
            for B in subgroups(V, q):
                t = (len(B) // len(B & signset(q))).bit_length()-1
                good = [j for j in range(1, m+1)
                        if all(red(z, 2**j) in signset(2**j) for z in B)]
                check(max(good) == m-t, a, m, B)
                for v in W:
                    # A sign for the reflection can independently be chosen.
                    actual = max(j for j in good if any(
                        mul(red(v, 2**j), z, 2**j) in signset(2**j)
                        for z in coboundaries(a, j)))
                    drop = (not t and m-a >= 3 and
                            red(v, 2**(m-a)) not in signset(2**(m-a)))
                    check(actual == m-t-int(drop), a, m, v, B, actual)
                    check(m-actual <= a+1)
                    sharp += (m-actual == a+1)
                    exceptional += drop
                    reflected = any(mul(v, z, q) in coboundaries(a, m) for z in B)
                    degree = len(B) if reflected else 2*len(B)
                    check(degree <= 2**(a+2), a, m, v, B)
                    total += 1
    check(exceptional and sharp)
    print("Twist and degree models", total, "exceptional drops", exceptional,
          "sharp losses", sharp)


def test_invariants():
    # Each pair is (chi, s). The fourth and fifth columns refer to
    # the fixed geometric quotient and the image of fixed elements.
    tested = 0
    for a in range(1, 7):
        for n in range(1, 9):
            q = 2**n
            h = 2**min(a, n)
            cases = [
                ([(1, 1)], h, h, h, h),
                ([(-1, -1)], min(q, 2*h), min(q, 2*h), h, min(q//2, h)),
                ([(1, -1)], 1, 1, 2, 1),
                ([(-1, 1)], 4, 2, 2, 2),
                ([(-1, 1), (1, -1)], 2, 2, 2, 1),
            ]
            for action, size, exponent, geometric, image in cases:
                A = ring(a, n)
                fixed = {z for z in A if all(
                    mul((chi, 0), z if s == 1 else conjugate(z, q), q) == z
                    for chi, s in action)}
                inv = {y for _, y in A
                       if all((chi*s-1)*y % q == 0 for chi, s in action)}
                ys = {y for _, y in fixed}
                check(len(inv) == geometric and len(ys) == image and ys <= inv,
                      a, n, action)
                if all(chi == 1 for chi, _ in action):
                    fixed = {(0, y) for y in ys}
                check(len(fixed) == size, a, n, action)
                check(all(mul(z, (exponent, 0), q) == (0, 0) for z in fixed))
                check(exponent == 1 or any(mul(z, (exponent//2, 0), q) != (0, 0)
                                           for z in fixed))
                tested += 1
    print("Rank-one invariant and image calculations", tested)


def test_cm():
    sizes = []
    for n in range(1, 10):
        q = 2**n
        chars = set()
        # Work at least modulo 8 to retain the quadratic character.
        Q = max(8, q)
        for z in product(range(1, Q, 2), range(0, Q, 2)):
            d = norm(z, Q) % 8
            sign = 1 if d in (1, 7) else -1
            r = mul((sign, 0), ratio(conjugate(z, Q), Q), Q)
            check(red(r, 8) == (1 if d in (1, 3) else 3, 0), z, d)
            chars.add(red(r, q))
        check(len(chars) == (1 if n == 1 else 2**max(1, n-2)), n)
        check(any(cyclic(z, q) == chars for z in chars))
        sizes.append(len(chars))
    print("CM ratio image sizes through modulus 512", *sizes)


def mm(x, y, q):
    a, b, c, d = x
    e, f, g, h = y
    return ((a*e+b*g) % q, (a*f+b*h) % q,
            (c*e+d*g) % q, (c*f+d*h) % q)


def test_matrices():
    W = (0, -1, 1, -1)
    J = (1, -1, 0, -1)
    tested = 0
    for m in range(1, 9):
        q = 2**m
        check(mm(J, J, q) == (1, 0, 0, 1))
        check(mm(mm(J, W, q), J, q) == mm(W, W, q))
        for a in range(1, m+1):
            R = (1, 2**a, 0, 1)
            check(mm(W, R, 2**a) == mm(R, W, 2**a))
            check(mm(W, R, 2**(a+1)) != mm(R, W, 2**(a+1)))
            for x, y in units(a, m):
                if norm((x, y), q) != 1:
                    continue
                z = (x, -y, y, x-y)
                check(mm(W, z, q) == mm(z, W, q))
                check(mm(R, z, q) == mm(z, R, q))
                vJ = mm(z, J, q)
                check(mm(vJ, vJ, q) == (1, 0, 0, 1))
                tested += 1
    print("Norm-one matrix checks", tested)


def test_curves():
    for b, p in ((1, 23), (3, 239)):
        check(16*(4-27*b*b) == -16*p)
        check(all(p % d for d in range(2, 1+isqrt(p))))
        check(all(x**3-x+b for x in range(-b, b+1)))
        check(48 % p)
    for a, b, disc, field, square in [
        (-3014658660, 150916472601529, -3**5*17**16*881**3,
         -2643, 3**2*17**8*881),
        (-26668521183591560, -1676372876256754456631251, -7**2*79**16*106123**3,
         -106123, 7*79**8*106123),
    ]:
        check(-64*a**3-27*(4*b+1)**2 == disc == field*square*square)
        check(all(field % (d*d) for d in range(2, 1+isqrt(abs(field)))))
    print("Discriminants and residual checks OK")


if __name__ == "__main__":
    test_group()
    test_twists()
    test_invariants()
    test_cm()
    test_matrices()
    test_curves()
