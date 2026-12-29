"""Finite exact checks for Algebraic splittings of perverse filtrations.

Python 3 and SymPy. All random choices use a fixed seed. The two-variable
models are filtered vector spaces. No geometric realization is assumed.
"""
from fractions import Fraction as Q
from random import Random
from itertools import product

from sympy import Matrix, Symbol, diag, eye, zeros, cancel


def comm(a, b):
    return a*b - b*a


def coeffs(n, b):
    return [(b**i + (-1)**i * (-1 + (1-(-b)**n)*Q(i, n)))
            / ((1+b)**2 * b**i) for i in range(n+1)]


def square_tests():
    tested, zero = 0, []
    ratios = (Q(1, 3), Q(1, 2), Q(2, 3), Q(1), Q(3, 2), Q(2), Q(3))
    for n, b in product(range(2, 65), ratios):
        c = coeffs(n, b)
        assert not c[0] and not c[-1]
        for i in range(1, n):
            assert c[i-1] + 2*b*c[i] + b*b*c[i+1] == 1
            if b != 1:
                assert c[i] or c[n-i]
                if not c[i]:
                    zero.append((b, n, i))
            tested += 1
        if b == 1:
            long, short = coeffs(n+1, b), coeffs(n-1, b)
            for i in range(1, n):
                assert ((n-i)*long[i]+i*short[i-1])/n > 0
    assert zero == [(Q(1, 2), 3, 2), (Q(2), 3, 1)]
    return tested


def hook_tests():
    count = 0
    for r, s in product(range(13), repeat=2):
        shape = [s+1]*r + [s] + [0]
        assert sum(shape) == r*s + r + s
        for a, b in product(range(r+1), range(s+1)):
            assert (shape[a] <= b) == (a == r and b == s)
            count += 1
    return count


def lowering(d, weights):
    """Compute the lowering from primitive kernels in the ordinary grading."""
    n = len(weights)
    basis, down = [], []
    for a in range(max(weights)+1):
        ids = [i for i, j in enumerate(weights) if j == -a]
        if not ids:
            continue
        sub = eye(n)[:, ids]
        for z in ((d**(a+1))*sub).nullspace():
            v = sub*z
            prev = zeros(n, 1)
            for i in range(a+1):
                basis.append(v)
                down.append(i*(a+1-i)*prev)
                prev, v = v, d*v
    assert len(basis) == n
    return (Matrix.hstack(*down)*Matrix.hstack(*basis).inv()).applyfunc(cancel)


def piece(m, p, k):
    return Matrix(len(p), len(p), lambda i, j: m[i, j] if p[i]-p[j] == k else 0)


def make_module(rects, rng):
    """Raising operators on a sum of rectangles, plus a filtered deformation."""
    coords = [(b, i, j) for b, (h, w) in enumerate(rects)
              for i in range(h+1) for j in range(w+1)]
    n = len(coords)
    p = [2*i-rects[b][0] for b, i, j in coords]
    q = [2*j-rects[b][1] for b, i, j in coords]
    total = [x+y for x, y in zip(p, q)]
    e, f, u = zeros(n), zeros(n), zeros(n)
    for k, (b, i, j) in enumerate(coords):
        h, w = rects[b]
        if i < h:
            e[coords.index((b, i+1, j)), k] = 1
        if j < w:
            f[coords.index((b, i, j+1)), k] = 1
        if j:
            continue
        for t, (c, l, shift) in enumerate(coords):
            width = rects[c][1]
            if (shift + w >= width and p[t]-p[k] < 2
                    and total[t]-total[k] == 2):
                a = rng.randrange(-2, 3)
                for v in range(width-shift+1):
                    u[t+v, k+v] += a
    assert comm(f, u).is_zero_matrix
    a = e+u
    g = eye(n)
    for i, j in product(range(n), repeat=2):
        if total[i] == total[j] and p[i] < p[j]:
            g[i, j] = rng.randrange(-2, 3)
    return p, q, total, e, f, g*a*g.inv(), g*f*g.inv()


def grading_basis(s, p):
    """Normalize eigenspace projectors to the identity on the graded pieces."""
    basis = eye(len(p))
    for k in set(p):
        proj = eye(len(p))
        for l in set(p)-{k}:
            proj = proj*(s-l*eye(len(p)))/(k-l)
        assert proj*proj == proj
        for i, j in enumerate(p):
            if k == j:
                basis[:, i] = proj[:, i]
    assert s*basis == basis*diag(*p)
    assert piece(basis, p, 0) == eye(len(p))
    return basis


def normalize(a, l, e, lower, p):
    """Solve the indicated adjoint systems over Q and check normal form."""
    n = len(p)
    for r in range(1, max(p)-min(p)+1):
        ids = [(i, j) for i, j in product(range(n), repeat=2) if p[i]-p[j] == -r]
        if not ids:
            continue
        rhs = -comm(lower, piece(a, p, 2-r))
        def vec(m):
            return Matrix([m[i, j] for i, j in ids])
        units = [eye(n)[:, i]*eye(n)[j, :] for i, j in ids]
        mat = Matrix.hstack(*(vec(comm(lower, comm(e, u))) for u in units))
        sol = mat.inv()*vec(rhs)
        g = eye(n)+sum((c*z for c, z in zip(sol, units)), zeros(n))
        a, l = g.inv()*a*g, g.inv()*l*g
    assert piece(a, p, 2) == e
    assert comm(lower, a-e).is_zero_matrix
    assert piece(l, p, 0) == l
    return a, l


def filtered_tests():
    t, z = Symbol("t"), Symbol("z")
    rng = Random(290128)
    count, nonzero = 0, 0
    examples = [[(1, 1)], [(1, 1), (2, 0)], [(1, 1), (0, 2)],
                [(2, 1), (1, 2)], [(1, 2), (0, 3)], [(2, 2)],
                [(3, 0), (0, 3), (2, 1)], [(1, 0), (0, 1), (2, 1)]]
    for rects in examples:
        for _ in range(3):
            p, q, j, e, f, a, l = make_module(rects, rng)
            le = lowering(e, p)
            lf = lowering(f, q)
            b = lowering(l+t*a, j)
            assert comm(l+t*a, b).applyfunc(cancel) == diag(*j)
            d = diag(*(z**(-k) for k in p))
            transported = (d*b.subs(t, z*z)*d.inv()).applyfunc(cancel)
            assert transported.subs(z, 0) == le+lf
            residue = b.applyfunc(lambda m: m.series(t, 0, 0).removeO().expand().coeff(t, -1))
            s = comm(a, residue)
            g = grading_basis(s, p)
            aa, ll = normalize(g.inv()*a*g, g.inv()*l*g, e, le, p)
            assert ll == f
            count += 1
            if aa != e:
                nonzero += 1
    assert nonzero
    return count, nonzero


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions are active.")
    print("Inverse recurrence checks:", square_tests())
    print("Hook dimension comparisons:", hook_tests())
    print("Filtered systems and non-pure normalized ample operators:", filtered_tests())
