#!/usr/bin/env python3
"""Exact finite checks for Four sheets and a sharp dimension bound.

Run with Python 3.10+ and assertions enabled. Only standard library modules
are needed. These tests do not address genericity, smoothness, descent,
Hodge theory, integrability, algebraicity of cycles or birational invariants.
"""

from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, prod
from random import Random


def eliminate(rows, vector=None):
    """Solve an invertible linear system over Q, or compute its determinant."""
    n = len(rows)
    work = [list(map(Q, row)) for row in rows]
    if vector is not None:
        for i in range(n):
            work[i].append(Q(vector[i]))
    det = Q(1)
    for i in range(n):
        pivot = next((j for j in range(i, n) if work[j][i]), None)
        if pivot is None:
            if vector is not None:
                raise ArithmeticError("singular pencil")
            return Q(0)
        if pivot != i:
            work[i], work[pivot] = work[pivot], work[i]
            det = -det
        d = work[i][i]
        det *= d
        work[i] = [x / d for x in work[i]]
        for j in range(i+1, n):
            if work[j][i]:
                c = work[j][i]
                work[j] = [x - c*y for x, y in zip(work[j], work[i])]
    if vector is None:
        return det
    solution = [Q(0)]*n
    for i in reversed(range(n)):
        solution[i] = work[i][-1] - sum(work[i][j]*solution[j]
                                        for j in range(i+1, n))
    return solution


def evaluations(marks, q, dual=False):
    for i, t in enumerate(marks):
        coeff = Q(1)
        if dual:
            coeff /= prod(t-x for j, x in enumerate(marks) if j != i)
        yield [coeff*t**j for j in range(q+2)]


def rows_for_pairs(evals, s):
    return [[x-r*y for x, y in zip(evals[2*i], evals[2*i+1])]
            for i, r in enumerate(s)]


def pencil(evals, s):
    """Affine forms on the pencil as pairs (constant, linear), k_infty = 1."""
    rows = rows_for_pairs(evals, s)
    points = []
    for condition in (-4, -2):  # P(0) and P(1)
        coeffs = eliminate(rows+[evals[-3], evals[condition]],
                           [0]*len(s)+[1, 0])
        points.append([sum(x*y for x, y in zip(row, coeffs)) for row in evals])
    line = [(x, y-x) for x, y in zip(*points)]
    assert line[-4][0] == 0 and line[-3] == (1, 0)
    assert sum(line[-2]) == 0
    scales = [line[-4][1], Q(1), line[-2][1], line[-1][1]]
    assert all(scales)
    lam = -line[-1][0] / line[-1][1]
    assert lam not in (0, 1)
    return line, lam, prod(s)**2 * prod(scales)


def minor_table(evals, s):
    rows = rows_for_pairs(evals, s)
    return {(i, j): eliminate(rows+[evals[i-4], evals[j-4]])
            for i, j in combinations(range(4), 2)}


def mul_mod(a, b, lam):
    """Multiply in Q[x]/(x^2-lam), which can also be split."""
    return (a[0]*b[0]+a[1]*b[1]*lam, a[0]*b[1]+a[1]*b[0])


def neg(p):
    return (-p[0], -p[1])


def test_pencil(marks, s):
    q = len(s)
    a = list(evaluations(marks, q))
    d = list(evaluations(marks, q, dual=True))
    for col1, col2 in product(zip(*a), zip(*d)):
        assert sum(x*y for x, y in zip(col1, col2)) == 0
    P, lam, c = pencil(a, s)
    D, ld, cd = pencil(d, [-1/r for r in s])
    assert ld == lam
    assert c*cd*lam**2*(1-lam)**2 == 1
    # The independent determinant calculation uses indices 0,inf,1,*.
    m = minor_table(a, s)
    assert m[1, 2]*m[0, 3] == lam*m[0, 2]*m[1, 3]
    assert m[0, 1]*m[2, 3] == (1-lam)*m[0, 2]*m[1, 3]
    # Specialize all but s_1 to zero. Test the six distinct roots.
    m0, m1, m2 = (minor_table(a, [x]+[0]*(q-1)) for x in range(3))
    assert all(m2[u]+m0[u] == 2*m1[u] for u in m0)
    assert len({m0[u]/(m0[u]-m1[u]) for u in m0}) == 6
    # Both signs of the bilinear locus at once, by x' = -x.
    b = [mul_mod(f, (g[0], -g[1]), lam) for f, g in zip(P, D)]
    assert all(b[2*i] == neg(b[2*i+1]) for i in range(q))
    assert b[-4] == b[-3] == neg(b[-2]) == neg(b[-1]) != (0, 0)


def test_elliptic(r, x, A):
    c = A**4*(1+r)**2
    z4 = c*x*(x-1)*(x-r**2)
    u = (1+r)**2*x/(x+r)**2
    assert z4/(A*(x+r))**4 == u*(1-u)
    # Differentiate u. Multiplication by z^3 removes the radical.
    du = (1+r)**2*((x+r)**2-2*x*(x+r))/(x+r)**4
    assert du*(A*(x+r))**3 == -(1+r)**2*A**3*(x-r)
    xp, zscale, dxp = r**2/x, r/x, -r**2/x**2
    assert c*xp*(xp-1)*(xp-r**2) == z4*zscale**4
    assert u == (1+r)**2*xp/(xp+r)**2 and (x+r)*zscale == xp+r
    for m, n in [(Q(1), Q(0)), (Q(0), Q(1)), (Q(3), Q(7))]:
        trace = m*x+n + (m*xp+n)*dxp/zscale**3
        assert trace == -(n-m*r)/r*(x-r)


def test_group():
    # Matrix entries are Gaussian units or zero. All these arithmetic
    # operations use exactly representable small integers.
    identity = (1, 0, 0, 1)
    tau, sigma = (1, 0, 0, -1), (0, 1, 1, 0)

    def multiply(A, B):
        return tuple(sum(A[2*i+k]*B[j+2*k] for k in range(2))
                     for i in range(2) for j in range(2))

    def fixed(A):
        return (A[0]-1)*(A[3]-1) == A[1]*A[2]

    def conjugate(A, B):
        inverse = tuple(A[i].conjugate() for i in (0, 2, 1, 3))
        return multiply(multiply(A, B), inverse)

    G = {tuple(c*x for x in M) for c in (1, -1, 1j, -1j)
         for M in (identity, tau, sigma, multiply(sigma, tau))}
    assert len(G) == 16 and {multiply(x, y) for x in G for y in G} == G
    S = {x for x in G if x != identity and fixed(x)}
    assert len(S) == 6 and all(multiply(x, x) == identity for x in S)
    assert all(not fixed(multiply(x, y)) for x, y in combinations(S, 2))
    classes = {frozenset(conjugate(g, x) for g in G) for x in S}
    assert len(classes) == 3 and all(len(c) == 2 for c in classes)
    # The canonical plane contains four points with no collinear triple.
    xy = [(1j**j, 1j**(-j)) for j in range(4)]
    for (a, b), (c, d), (e, f) in combinations(xy, 3):
        assert (a-e)*(d-f) != (c-e)*(b-f)


def test_costs():
    columns = cases = 0
    for q in range(2, 61):
        a = q+1
        assert comb(q+2, a) == comb(q+2, 1) == a+1
        for j in range(1, 2*a):
            # Extremal weights by counting chosen entries from the p block.
            counts = range(max(0, j-q), min(j, q+2)+1)
            w = max(counts)-min(counts)
            assert w == min(j, 2*a-j, q)
            assert min(j, 2*a-j)-w == int(j == a)
            columns += 1
        for s in range(1, 38):
            for b in range(43):
                d = s*q
                while d+b < s*a:
                    d += 2
                t = min(b, s)
                built = t*q + ((s-t)//2)*(2*a) + ((s-t) % 2)*(a+1)
                assert d == built == s*q + 2*((max(s-b, 0)+1)//2)
                cases += 1
    print(f"Checked {columns} column spreads and {cases} degree budgets.")


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions for these checks.")
    rng = Random(53)
    for q in range(2, 10):
        for _ in range(6):
            marks = rng.sample(range(3, 5000), 2*q+4)
            s = [Q(rng.randrange(3, 397), rng.randrange(3, 389))
                 for _ in range(q)]
            test_pencil(marks, s)
    print("Checked 48 exact pencils, dual scales, six minors and both signs.")
    for _ in range(400):
        r, x, A = (Q(rng.randrange(2, 1000), 1001) for _ in range(3))
        test_elliptic(r, x, A)
    print("Checked 400 elliptic substitutions, derivatives and traces.")
    test_group()
    print("Checked the order-16 matrix group, six stabilizers in three classes,")
    print("and all four triples on the canonical conic.")
    test_costs()


if __name__ == "__main__":
    main()
