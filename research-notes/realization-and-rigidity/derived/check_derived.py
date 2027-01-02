#!/usr/bin/env python3
"""Finite consistency tests for Smooth generation by derived blow-ups.

Part I checks the relative Jacobian on the affine charts of the universal
derived blow-up, including fibers with excess.

Part II compares two calculations in a change of orientation of ordinary
Chow groups on projective spaces. If c1(L) = u(t) = t / D(t), where t is
the Chow first Chern class, smooth pushforward uses the characteristic
factor product D(t_i) of the relative tangent. Here D(0) = 1. All series
are truncated. Only the independent fixed-point calculation uses
rational numbers. No finite calculation establishes the theorem.
"""

from fractions import Fraction
from itertools import product
from math import prod


def rank(rows, p):
    """Row rank modulo p over a small prime field."""
    a = [list(row) for row in rows]
    if not a:
        return 0
    i = 0
    for j in range(len(a[0])):
        pivot = next((h for h in range(i, len(a)) if a[h][j] % p), None)
        if pivot is None:
            continue
        a[i], a[pivot] = a[pivot], a[i]
        inv = pow(a[i][j], -1, p)
        a[i] = [(v * inv) % p for v in a[i]]
        for k in range(i + 1, len(a)):
            t = a[k][j]
            a[k] = [(v - t * w) % p for v, w in zip(a[k], a[i])]
        i += 1
    return i


def chart_tests():
    matrices = directions = 0
    for p, c, n in [(2, 1, 0), (3, 1, 3), (2, 4, 3), (3, 3, 2), (5, 2, 2)]:
        lines = [(i, (0,) * i + (1,) + t)
                 for i in range(c)
                 for t in product(range(p), repeat=c - i - 1)]
        for a in product(range(p), repeat=c * n):
            jac = [a[j * n:(j + 1) * n] for j in range(c)]
            r = rank(jac, p)
            singular = 0
            for i, v in lines:
                # The exceptional equations are f_j - (v_j/v_i) f_i.
                projected = [[(x - v[j] * y) % p for x, y in zip(row, jac[i])]
                             for j, row in enumerate(jac) if j != i]
                bad = rank(projected, p) < c - 1
                inside = rank([row + (w,) for row, w in zip(jac, v)], p) == r
                assert bad == (r < c - 1 or (r == c - 1 and inside))
                singular += bad
                directions += 1
            if r == c:
                expected = 0
            elif r == c - 1:
                expected = (p ** (c - 1) - 1) // (p - 1)
            else:
                expected = (p ** c - 1) // (p - 1)
            assert singular == expected
            matrices += 1
    return matrices, directions


# Truncated bivariate polynomials in the ambient hyperplane h and the base
# hyperplane x. Only homogeneous terms through deg = d + c - 1 are needed.
def add(*polys):
    out = {}
    for poly in polys:
        for i, v in poly.items():
            out[i] = out.get(i, 0) + v
    return {i: v for i, v in out.items() if v}


def mul(a, b, deg):
    out = {}
    for (i, j), v in a.items():
        for (k, m), w in b.items():
            if i + j + k + m <= deg:
                key = (i + k, j + m)
                out[key] = out.get(key, 0) + v * w
    return {i: v for i, v in out.items() if v}


def power(a, n, deg):
    out = {(0, 0): 1}
    for _ in range(n):
        out = mul(out, a, deg)
    return out


def series(coeffs, a, deg):
    out = {}
    for v in reversed(coeffs):
        out = add(mul(out, a, deg), {(0, 0): v})
    return out


def complete(a, d):
    """Coefficients of product (1 - a_i t)^(-1)."""
    seq = [1] + [0] * d
    for s in a:
        for j in range(1, d + 1):
            seq[j] += s * seq[j - 1]
    return seq


def coordinate(D, deg):
    """Coefficients of t/D(t)."""
    u = [0, 1]
    for j in range(2, deg + 1):
        u.append(-sum(D[i] * u[j - i] for i in range(1, min(len(D), j))))
    return u


def via_embedding(a, b, d, k, sign, D):
    """Formula (5) with N tensor U = sum O(-a_i), U = O(b).

    On P^d let N tensor U embed in a large trivial rank m bundle and let
    Q be the quotient. For the factor from Q(1), the ordinary top Chern
    class contributes sum h_j(a) x^j h^(m-c-j). The remaining orientation
    factors multiplied by D(h)^m simplify by Whitney to product D(h-a_i x).
    Picking h^(m-1) then only needs the h^(c-1+j) coefficients below.
    """
    c = len(a)
    deg = d + c - 1
    u = coordinate(D, deg)
    coord = {(1, 0): sign, (0, 1): sign * b}
    integrand = power(series(u, coord, deg), k, deg)
    for t in a:
        integrand = mul(integrand, series(D, {(1, 0): 1, (0, 1): -t}, deg), deg)
    h = complete(a, d)
    return [sum(h[j] * integrand.get((c - 1 + j, i - j), 0)
                for j in range(i + 1)) for i in range(d + 1)]


def via_interpolation(a, b, d, k, sign, D):
    """Projective bundle integration by Lagrange interpolation.

    If the summands of N have degrees -w_i, the dual tautological Chow
    hyperplane restricts to w_i x. Reduce the integrand modulo the monic
    relation product (h - w_i x), then take the h^(c-1) coefficient.
    """
    c = len(a)
    w = [t + b for t in a]
    deg = d + c - 1
    u = coordinate(D, deg)
    out = [Fraction(0) for _ in range(1 + deg)]
    for s in w:
        top = power(series(u, {(0, 1): sign * s}, deg), k, deg)
        diffs = [s - t for t in w if s != t]
        for t in diffs:
            top = mul(top, series(D, {(0, 1): t}, deg), deg)
        den = prod(diffs)
        for (_, i), v in top.items():
            out[i] += Fraction(v, den)
    assert not any(out[:c - 1])
    return out[c - 1:]


def bundle_tests():
    count = nontrivial = 0
    d = 5
    for c in range(1, 7):
        a = [i * i + 1 for i in range(c)]
        for D in ([1], [1, 1], [1, -3, 5, 0, -7], [1, 0, 0, 13, 1, 2]):
            for b in (-11, -1, 0, 4):
                for sign, k in [(1, i) for i in range(c + 3)] + [(-1, c - 1)]:
                    result = via_embedding(a, b, d, k, sign, D)
                    assert result == via_interpolation(a, b, d, k, sign, D)
                    if k >= c - 1:
                        expected = sign ** (c - 1) if k == c - 1 else 0
                        assert result[0] == expected
                        nontrivial += any(result[1:])
                    count += 1
    return count, nontrivial


if __name__ == "__main__":
    matrices, directions = chart_tests()
    count, nontrivial = bundle_tests()
    print(f"Checked {matrices} Jacobians and {directions} exceptional directions.")
    print(f"Verified {count} projective bundle integrations.")
    print(f"Nonzero corrections in degrees k >= c - 1: {nontrivial}.")

