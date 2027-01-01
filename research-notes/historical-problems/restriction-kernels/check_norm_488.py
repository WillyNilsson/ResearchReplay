#!/usr/bin/env python3
"""Degree 488 example. Exact checks using only the Python standard library.
Reconstruct the plus modular symbol at level 37 from the defining relations
and the T_2 eigenvalue. No database or numerical L-values are used.
"""
from math import gcd, isqrt

if not __debug__:
    raise SystemExit("Assertions required. Run without -O.")


def prime(p):
    return p > 1 and all(p % j for j in range(2, isqrt(p) + 1))


def count(p):
    # y^2+y = x^3-x. Include infinity.
    assert p % 2 and prime(p)
    return 1 + sum(1 if r == 0 else 2 if pow(r, (p-1)//2, p) == 1 else 0
                   for x in range(p) for r in [(4*(x**3-x)+1) % p])


def point_order(p):
    # Work with the translated y coordinate y+1/2.
    half = pow(2, -1, p)
    x, y = 0, half
    for i in range(1, count(p)+1):
        assert (y*y-x**3+x-half**2) % p == 0
        if not x and y == (-half) % p:
            return i+1
        slope = (y-half)*pow(x, -1, p) if x else -1  # tangent at (0,1/2)
        new_x = (slope**2-x) % p
        x, y = new_x, (-half-slope*new_x) % p
    raise AssertionError("Group order check failed")


LEVEL = 37
WIDTH = LEVEL + 1
INFINITY = LEVEL


def label(c, d):
    return (d*pow(c, -1, LEVEL)) % LEVEL if c % LEVEL else INFINITY


def manin(t):
    return (0, 1) if t == INFINITY else (1, t)


def path(x, y, multiplier, row):
    # Add multiplier times {x/y, infinity} to the path.
    # Each edge corresponds to [b x; d y] with b*y-d*x=1.
    while y:
        d = (-pow(x, -1, y)) % y
        b = (1+x*d)//y
        assert b*y-d*x == 1 and 0 <= d < y
        row[label(d, y)] += multiplier
        x, y = b, d


def equations():
    for t in range(WIDTH):
        c, d = manin(t)
        for indices in [(t, label(d, -c)),  # S
                        (t, label(d, -c-d), label(-c-d, c))]:  # R
            row = [0]*WIDTH
            for index in indices:
                row[index] += 1
            yield row
        # Reflection on rational endpoints.
        row = [0]*WIDTH
        row[t] += 1
        row[label(c, -d)] -= 1
        yield row
        # T_2+2 on {g(0),g(infty)}, with g=[0 -1;1 t] or identity.
        row = [0]*WIDTH
        row[t] = 2
        ends = [(0, 1), (1, 0)] if t == INFINITY else [(-1, t), (0, 1)]
        for (x, y), sign in zip(ends, [1, -1]):
            for a, b in [(2*x, y), (x, 2*y), (x+y, 2*y)]:
                common = gcd(a, b)
                path(a//common, b//common, sign, row)
        yield row


def symbol(modulus):
    rows = list(equations())
    pivots = []
    for j in range(WIDTH):
        r = len(pivots)
        k = next((i for i in range(r, len(rows)) if rows[i][j] % modulus), None)
        if k is None:
            continue
        rows[r], rows[k] = rows[k], rows[r]
        inv = pow(rows[r][j], -1, modulus)
        rows[r] = [(x*inv) % modulus for x in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][j] % modulus:
                v = rows[i][j]
                rows[i] = [(x-v*y) % modulus for x, y in zip(rows[i], rows[r])]
        pivots.append(j)
    assert len(pivots) == WIDTH-1
    free, = set(range(WIDTH))-set(pivots)
    coeff = [0]*WIDTH
    coeff[free] = 1
    for i, j in enumerate(pivots):
        coeff[j] = (-rows[i][free]) % modulus
    # Lift the short representative and check all relations over Z.
    coeff = [v if v <= modulus//2 else v-modulus for v in coeff]
    for row in equations():
        assert sum(a*b for a, b in zip(row, coeff)) == 0
    return coeff


def trim(a):
    while a and not a[-1]:
        a.pop()
    return a


def polygcd(a, b, q):
    a, b = trim(a[:]), trim(b[:])
    while b:
        while len(a) >= len(b):
            scalar = a[-1]*pow(b[-1], -1, q) % q
            j = len(a)-len(b)
            for i, x in enumerate(b):
                a[i+j] = (a[i+j]-scalar*x) % q
            trim(a)
        a, b = b, a
    return [x*pow(a[-1], -1, q) % q for x in a]


def example():
    assert prime(37) and prime(977) and prime(61)
    assert 4*4**3-27*2**2 == 148 == 4*37
    assert 2**2 * 148 < 9**2 * 3**2  # Minkowski bound < 3
    assert count(17) == point_order(17) == 18
    assert count(977) == 950 and point_order(977) == 475
    assert gcd(488, 475) == 1
    assert [r for r in range(2) for s in range(2)
            if (s*s+s-r**3+r) % 2 == 0] == [0, 0, 1, 1]
    primes = [3907, 5861, 7817]
    assert all(prime(q) and q % 977 in (1, 976) for q in primes)
    cards = [count(q) for q in primes]
    assert cards == [3892, 5940, 7735] and gcd(*cards) == 1
    print("Reduction orders at split primes:", cards)
    print("Orders of (0,0) at 17 and 977:", point_order(17), point_order(977))
    assert len({pow(3, j, 977) for j in range(976)}) == 976
    q = 101
    assert prime(q)
    values = symbol(q)
    print("Unique integral plus T2=-2 line, primitive vector:", values)
    poly = []
    for j in range(976):
        row = [0]*WIDTH
        path(pow(3, j, 977), 977, 1, row)
        poly.append(sum(x*y for x, y in zip(values, row)))
    assert poly[:488] == poly[488:]
    a = poly[:488]
    assert sum(a) == 0
    result = polygcd([v % q for v in a], [q-1]+[0]*487+[1], q)
    print("GCD with X^488-1 modulo", q, "in ascending order:", result)
    assert result == [q-1, 1]
    print("All 487 nontrivial even twists pass the exact nonvanishing test.")


if __name__ == "__main__":
    example()
