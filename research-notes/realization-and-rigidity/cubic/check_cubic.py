#!/usr/bin/env python3
"""Exact finite illustrations for the cubic intersection criterion.

Requires Python >= 3.10 and SymPy. Uses rational arithmetic. No remote data.
These tests concern the indicated linear algebra and sample Chow ring models.
They do not test comparison of distinct cohomology theories.
"""
from itertools import combinations_with_replacement, product
from math import comb
from random import Random

from sympy import Matrix, Poly, Rational as Q, eye, symbols, zeros


def columns(vectors, n):
    return Matrix.hstack(*vectors) if vectors else zeros(n, 0)


def intersection(a, b):
    """Basis matrix for the intersection of two column spaces."""
    k = a.row_join(-b).nullspace()
    v = [a * w[:a.cols, :] for w in k]
    return columns(columns(v, a.rows).columnspace(), a.rows)


def change_of_basis(n, seed):
    rng = Random(seed)
    P = eye(n)
    for _ in range(4 * n):
        i, j = rng.sample(range(n), 2)
        P[:, i] += rng.choice((-2, -1, 1, 2)) * P[:, j]
    return P


def algebra():
    """Basis 1,x,x^2,x^3,x^4,y with xy=0 and y^2=x^4.

    y has degree 2. Thus degree one does not generate the ring.
    """
    def mul(a, b):
        out = zeros(6, 1)
        for i in range(5):
            out[i] = sum(a[j] * b[i-j] for j in range(i+1))
        out[4] += a[5] * b[5]
        out[5] = a[0] * b[5] + a[5] * b[0]
        return out

    return mul, (0, 1, 2, 3, 4, 2)


def cubic_reconstruction():
    mul, _ = algebra()
    e = eye(7)
    count = 0

    def times(a, b):
        return Matrix([a[0] * b[0]]).col_join(mul(a[1:, :], b[1:, :]))

    for k in range(1, 5):
        P = change_of_basis(7, k)
        s = Matrix([1, 2, -k, 0, k+1, 1])
        scale = Q(-2-k, 5+k)

        def trace(v):
            return scale * (v[0] + mul(s, v[1:, :])[4])

        # The seven matrices are the slices B(e_i,-,-) in a mixed basis.
        m = [Matrix(7, 7, lambda i, j: trace(times(P[:, l], times(P[:, i], P[:, j]))))
             for l in range(7)]
        unit_image = Matrix([k+1, -k, 1, 3, 0, -1, 1])
        u = P.inv() * unit_image
        hessian = sum((u[i] * m[i] for i in range(7)), zeros(7))
        assert hessian.det() != 0
        # A nonunit in the first factor gives a singular contraction.
        bad = P.inv() * e[:, 0]
        assert sum((bad[i] * m[i] for i in range(7)), zeros(7)).rank() == 1
        L = Matrix.hstack(*(times(unit_image, e[:, i]) for i in range(7)))
        iso = L.inv() * P
        recovered = [hessian.inv() * mi for mi in m]
        for i, j in product(range(7), repeat=2):
            a = recovered[i][:, j]
            assert iso * a == times(iso[:, i], iso[:, j])
            count += 1
    return count


def weight_filtration():
    mul, degrees = algebra()
    n = len(degrees)
    e = eye(n)
    count = 0
    for k in range(1, 5):
        P = change_of_basis(n, k + 40)
        # A nonhomogeneous lift of x, with arbitrary higher terms.
        L = Matrix([0, k, 1, -k, 2, k+2])
        N = P * Matrix.hstack(*(mul(L, e[:, i]) for i in range(n))) * P.inv()
        kernels = [columns((N**i).nullspace(), n) for i in range(1, 6)]
        images = [columns((N**j).columnspace(), n) for j in range(5)]
        both = {(i, j): intersection(kernels[i], images[j])
                for i, j in product(range(5), repeat=2)}
        for s in range(-5, 6):
            W = columns([v for (i, j), v in both.items() if i-j <= s], n)
            expected = columns([P[:, i] for i, d in enumerate(degrees) if 4-2*d <= s], n)
            assert W.rank() == expected.cols == W.row_join(expected).rank()
            count += 1
    return count


def divisor_markings():
    # Base P^3 x P^3 x P^7. The degrees <= 3 have no polynomial relations.
    x, y, h = symbols("x y h")
    variables = [x, y, h]
    marks = [0, x+y, 2*x-y, -3*y]
    ranks = [15, 17, 18, 21]
    scales = [Q(2, 3), Q(-7, 4), Q(9, 2), Q(-1, 5)]
    recovered = []
    for i, (D, b, a) in enumerate(zip(marks, ranks, scales)):
        u = (2-i)*x + (3*i-2)*y + (i+1)*h
        # First coefficients of (z-u)^b - a*(h+D)*(z-u)^(b-1).
        coeff = [1] + [(comb(b, j)*(-u)**j -
                        comb(b-1, j-1)*a*(h+D)*(-u)**(j-1)).expand()
                       for j in range(1, 4)]
        center = -coeff[1] / b
        c = [sum(coeff[t] * comb(b-t, j-t) * center**(j-t) for t in range(j+1)).expand()
             for j in range(4)]
        assert c[1] == 0
        monomials = [variables[i] * variables[j] * variables[k]
                     for i, j, k in combinations_with_replacement(range(3), 3)]

        def vector(f):
            p = Poly(f, *variables)
            return Matrix([p.coeff_monomial(m) for m in monomials])

        A = Matrix.hstack(*(vector(z * c[2]) for z in variables))
        target = vector(Q(3*b, 2*(b-2)) * c[3])
        assert A.rank() == 3
        sol = A.gauss_jordan_solve(target)[0]
        delta = (Matrix(variables).dot(sol)).expand()
        assert (delta - a*(h+D)).expand() == 0
        assert (center - delta/b - u).expand() == 0
        recovered.append(delta)

    for D, delta in zip(marks, recovered):
        adjusted = delta * recovered[0].coeff(h) / delta.coeff(h) - recovered[0]
        assert (adjusted/scales[0] - D).expand() == 0

    # In the truncated ring, a linear form has largest nonzero power
    # sum(b_i-1) over its active coordinates, by the multinomial theorem.
    lines = 0
    for i, b in enumerate(ranks):
        for v in product((-1, 0, 1), repeat=len(ranks)):
            if not any(v[i:]):
                continue
            zero_power = sum(d-1 for d, vj in zip(ranks, v) if vj) < b
            assert zero_power == (v[i] != 0 and sum(bool(c) for c in v) == 1)
            lines += 1
    return len(marks), lines


def primitive_factor_test():
    count = mixed = 0
    # Tensor two strings starting in ordinary degrees a,b on factors of
    # dimensions n,m. Include odd/odd terms in even total degree.
    for n, m in product(range(9), range(7)):
        for a, b in product(range(n+1), range(m+1)):
            for u, v in product(range(n-a+1), range(m-b+1)):
                degree = a + 2*u + b + 2*v
                if degree % 2 or degree > n:
                    continue
                killed = u + n - degree + 1 > n-a
                assert killed == (b == v == u == 0)
                count += 1
                mixed += a % 2
    assert mixed > 0
    return count, mixed


def graph_quotient():
    # Blow up P^1 x P^1 x P^N along disjoint degree-d graphs at distinct
    # auxiliary points. x,y come from the lines and h from the last factor.
    N = 3
    c = N+1
    degrees = [0, 1, 2, 5]
    base = list(product(range(2), range(2), range(N+1)))
    exc = [(d, i, a) for d in degrees for i in range(2) for a in range(1, c)]
    r = len(base) + len(exc)
    I = eye(r)

    def z(i, j, k):
        return I[:, base.index((i, j, k))] if (i, j, k) in base else zeros(r, 1)

    def e(d, i, a):
        if i >= 2:
            return zeros(r, 1)
        if a == c:
            # E^c = 2*d*x*E^(c-1) + (-1)^(c-1)*(y+d*x)*h^N.
            return 2*d*e(d, i+1, a-1) + (-1)**(c-1)*(z(i, 1, N)+d*z(i+1, 0, N))
        return I[:, len(base) + exc.index((d, i, a))]

    h = Matrix.hstack(*(z(i, j, k+1) for i, j, k in base), zeros(r, len(exc)))
    quotient = h.row_join(columns(h.nullspace(), r))
    assert r - quotient.rank() == 4
    ops = []
    for d in degrees:
        op = Matrix.hstack(*(d**j*e(d, i+j, 1) if not k else zeros(r, 1)
                             for i, j, k in base),
                           *(e(d, i, a+1) if delta == d else zeros(r, 1)
                             for delta, i, a in exc))
        ops.append(op)
        assert op*h == h*op == zeros(r)
        square = op**2
        assert op.rank() - square.rank() == 2
        assert square.row_join(op*quotient).rank() == square.rank()
        x, y = op*z(1, 0, 0), op*z(0, 1, 0)
        assert square.row_join(x).rank() == square.rank()+1
        assert square.row_join(y-d*x).rank() == square.rank()
    for i, A in enumerate(ops):
        for B in ops[:i]:
            assert A*B == B*A == zeros(r)
    return degrees


def main():
    if not __debug__:
        raise SystemExit("Run without -O so that all assertions are enabled.")
    print("cubic product comparisons", cubic_reconstruction())
    print("weight filtration cuts", weight_filtration())
    print("divisors and truncated-line tests", divisor_markings())
    print("primitive string positions and odd pairs", primitive_factor_test())
    print("recovered graph degrees", graph_quotient())


if __name__ == "__main__":
    main()

