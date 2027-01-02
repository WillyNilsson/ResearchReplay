"""Finite checks for the interpolating finite flat group.
Run with standard Python 3. No external files or libraries are needed.

We use the nonreduced ring
  A = (Z/l^2 Z)[w] / Phi_l(1+w^2)
and parameters zeta=1+w^2, u=v=w, so uv=zeta-1.
This includes the common closed point where both u and v vanish.
No Vandermonde inversion at colliding evaluation sections is assumed.
"""

from functools import lru_cache
from itertools import permutations
from math import comb


def test(p):
    N = p ** 2
    degree = 2 * p - 2
    zero = {}
    one = {(0, 0, 0): 1}
    t = {(1, 0, 0): 1}
    s = {(0, 1, 0): 1}
    w = {(0, 0, 1): 1}

    def add(*polys):
        h = {}
        for f in polys:
            for a, b in f.items():
                h[a] = (h.get(a, 0) + b) % N
        return {a: b for a, b in h.items() if b}

    def scale(c, f):
        return {a: (c * b) % N for a, b in f.items() if (c * b) % N}

    @lru_cache(maxsize=None)
    def monomial(i, j, k):
        if k >= degree:
            return add(*(scale(-comb(p, r), monomial(i, j, k - degree + 2 * (r - 1)))
                         for r in range(1, p)))
        if i >= p:
            return add(*(scale(-c, monomial(i - p + d, j, k + e))
                         for d, g in enumerate(f[:-1]) for (_, _, e), c in g.items()))
        if j >= p:
            return add(*(scale(-c, monomial(i, j - p + d, k + e))
                         for d, g in enumerate(f[:-1]) for (_, _, e), c in g.items()))
        return {(i, j, k): 1}

    def multiply(*polys):
        h = one
        for g in polys:
            total = {}
            for (i, j, k), a in h.items():
                for (u, v, r), b in g.items():
                    for xyz, c in monomial(i + u, j + v, k + r).items():
                        total[xyz] = (total.get(xyz, 0) + a * b * c) % N
            h = {xyz: c for xyz, c in total.items() if c}
        return h

    def evaluate(coeffs, x):
        y = zero
        for c in reversed(coeffs):
            y = add(c, multiply(y, x))
        return y

    def op(x, y):
        return add(x, y, multiply(w, x, y))

    roots = [{(0, 0, 2 * j - 1): comb(i, j) for j in range(1, i + 1)}
             for i in range(p)]
    f = [one]
    for root in roots:
        f = [add(u, scale(-1, multiply(v, root)))
             for u, v in zip([zero] + f, f + [zero])]
    assert f[-1] == one

    assert evaluate(f, t) == evaluate(f, s) == evaluate(f, op(t, s)) == zero
    assert add(one, multiply(w, op(t, s))) == multiply(add(one, multiply(w, t)),
                                                       add(one, multiply(w, s)))
    assert multiply(*([add(one, multiply(w, t))] * p)) == one
    z = zero
    for _ in range(p):
        z = op(z, t)
    assert z == zero
    for i, x in enumerate(roots):
        for j, y in enumerate(roots):
            assert op(x, y) == roots[(i + j) % p]

    def determinant_norm(g):
        # Multiplication on basis 1,t,...,t^(p-1) over A[s]/f(s).
        columns = []
        for j in range(p):
            elem = multiply(g, monomial(j, 0, 0))
            columns.append([{(0, b, c): v for (a, b, c), v in elem.items() if a == i}
                            for i in range(p)])
        det = zero
        for perm in permutations(range(p)):
            inv = sum(perm[i] > perm[j] for i in range(p) for j in range(i + 1, p))
            term = multiply(*(columns[i][row] for i, row in enumerate(perm)))
            det = add(det, scale((-1) ** inv, term))
        return det

    for a in range(1, 4):
        coeffs = [add(scale(a + j * j, one), scale(a * j, w)) for j in range(p)]
        norm = multiply(*(evaluate(coeffs, x) for x in roots))
        assert norm == determinant_norm(evaluate(coeffs, t))
        shifted = multiply(*(evaluate(coeffs, op(x, s)) for x in roots))
        assert shifted == norm == determinant_norm(evaluate(coeffs, op(t, s)))
    # On a projective chart include all nontrivial subgroups.
    for d in range(1, 8):
        projective_dimension = 2 * p * d + 1
        for subgroup_order in range(2, p):
            fibre_dim = max(len(range(i, projective_dimension + 1, subgroup_order)) - 1
                            for i in range(subgroup_order))
            assert p * d + fibre_dim < projective_dimension
    print("l =", p, "modulus", N, "rank A", degree,
          "group law, character, translated determinant norms and dimension pass")


if __name__ == "__main__":
    for prime in (2, 3, 5):
        test(prime)
