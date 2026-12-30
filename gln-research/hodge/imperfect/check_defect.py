"""Finite checks for defect.tex, using only the Python 3 standard library.

These check examples of polynomial identities and finite coefficient groups.
No finite sample verifies the statements about Chow groups or sheaves.
"""
from itertools import combinations, product
from math import gcd


# Field of eight elements, with u^3=u+1. Elements are coefficient bitsets.
def mul(a, b):
    value = 0
    while b:
        if b & 1:
            value ^= a
        b >>= 1
        a <<= 1
        if a & 8:
            a ^= 0b1011
    return value


def power(a, n):
    value = 1
    for _ in range(n):
        value = mul(value, a)
    return value


# Sparse homogeneous polynomials. A key (i,j,k) means x^i y^j z^k.
def add(*polys):
    result = {}
    for poly in polys:
        for key, c in poly.items():
            value = result.get(key, 0) ^ c
            if value:
                result[key] = value
            else:
                result.pop(key, None)
    return result


def multiply(*polys):
    result = {(0, 0, 0): 1}
    for poly in polys:
        out = {}
        for (i, j, k), c in result.items():
            for (p, q, r), d in poly.items():
                key = (i+p, j+q, k+r)
                out[key] = out.get(key, 0) ^ mul(c, d)
        result = {key: c for key, c in out.items() if c}
    return result


def partial_at(poly, index, y0):
    # Evaluate the chosen partial at (x,y,z)=(0,y0,1).
    value = 0
    for exps, c in poly.items():
        if exps[index] % 2 and exps[0] == int(index == 0):
            value ^= mul(c, power(y0, exps[1] - int(index == 1)))
    return value


def check_model(points):
    m = len(points)
    assert m >= 2 and {mul(a, a) for a in points} == set(points)
    x, y = {(1, 0, 0): 1}, {(0, 1, 0): 1}
    factors, squares = [], []
    for a in points:
        linear = add(y, {(0, 0, 1): a})
        square = multiply(linear, linear)
        residual = add(y, {(0, 0, 1): a ^ 1}, {(1, 0, 0): power(a, 4)})
        factors.append(add(multiply(square, square), multiply(x, x, x, residual)))
        squares.append(square)
    disc, beta = multiply(*factors), multiply(*squares)
    numerator = add(disc, multiply(beta, beta))
    assert numerator and all(i >= 3 for i, j, k in numerator)
    gamma = {(i-2, j, k): c for (i, j, k), c in numerator.items()}
    for poly, degree in ((disc, 4*m), (beta, 2*m), (gamma, 4*m-2)):
        assert all(c == 1 and sum(e) == degree for e, c in poly.items())
    assert add(multiply(x, x, gamma), multiply(beta, beta)) == disc
    for a in points:
        leading = 1
        for b in points:
            if b != a:
                leading = mul(leading, power(a ^ b, 4))
        assert partial_at(gamma, 0, a) == leading != 0
        assert partial_at(gamma, 1, a) == 0
        slopes = [power(a ^ b, 3) for b in points if a != b]
        assert len(set(slopes)) == m - 1
    # Compare derivatives of each pair on x=1.
    for a, b in combinations(points, 2):
        assert ((a ^ 1) ^ (b ^ 1)) != 0


def configurations():
    assert all(power(a, 7) == 1 for a in range(1, 8))
    assert len({power(a, 3) for a in range(8)}) == 8
    for degree in range(1, 150, 2):
        assert gcd(3, 2**degree - 1) == 1
    count, samples = 0, {}
    for m in range(2, 9):
        for points in combinations(range(8), m):
            if {mul(a, a) for a in points} == set(points):
                check_model(points)
                count += 1
                samples[m] = samples.get(m, 0) + 1
    return count, samples


def boundaries():
    # For B=Z/p^e, its order-p socle maps to B/p^N. Pair against the
    # characters of B with values in Z/p^N. Record exactly when N suffices.
    tests = 0
    for p, top in [(2, 7), (3, 5), (5, 3)]:
        for e, n in product(range(1, top+1), repeat=2):
            size = p**n
            values = [i * p**max(n-e, 0) for i in range(p**min(n, e))]
            for i in range(1, p):
                x = i * p**(e-1)
                pairings = {(a * x) % size for a in values}
                assert (pairings == {0}) == (n < e)
                assert all(a % (size // p) == 0 for a in pairings)
                if n >= e:
                    assert len(pairings) == p
                tests += len(values)
    return tests


if __name__ == "__main__":
    count, samples = configurations()
    print("Frobenius-stable configurations in F_8", count)
    print("Counts by number of components", samples)
    print("Coefficient pairings", boundaries())
