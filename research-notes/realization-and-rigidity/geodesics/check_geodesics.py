"""Root certificates for the four-event geodesic example.

Python 3.10+, mpmath and sympy. Jobs in cyclic order 1, 2, 4, 3.
We verify lower bounds on numbers of distinct simple roots at an
explicit rational parameter. These are complex solutions of the
stationary equations, not competing real shortest paths. The large
boundary coefficients below need not be individual unit displacements.

Numerical predictions only locate candidate centers and inverse
Jacobians. All acceptance tests use rational arithmetic. The last part
of the script checks the two examples of strict unit data separately.
"""
import itertools as it
import math
from fractions import Fraction as Q

import mpmath as mp
import sympy as sp

mp.mp.dps = 95
A = (2, 3, 7, 13)
B = (19, 17, 5, 23)
V = tuple(range(4))
EPS = Q(1, 10**12)
RADIUS = Q(1, 10**36)
SCALE = 10**68
assert sum(A) == 25 and sum(B) == 64


def number(x):
    return mp.mpf(x.numerator) / x.denominator


def partitions(vertices):
    if not vertices:
        yield ()
        return
    first, *rest = vertices
    for bitset in it.product([0, 1], repeat=len(rest)):
        chosen = (first,) + tuple(i for i, b in zip(rest, bitset) if b)
        # A connected proper subset of the cycle is an interval.
        if len(chosen) == 2 and (chosen[1] - first) % 4 == 2:
            continue
        leftover = [i for i in rest if i not in chosen]
        for tail in partitions(leftover):
            yield (chosen,) + tail


def cycle_predictors(T, w):
    """Eliminate the common circulation and reconstruct signed offsets."""
    T = Q(T)
    p = [a / T**2 - b / (1 - T)**2 for a, b in zip(A, B)]
    assert sum(p) == 0
    k = list(it.accumulate(p))
    z = sp.Symbol("z")
    den = [z + ki for ki in k]
    # The four step squares are w_i/(z+k_i).
    # Multiply them all by the same denominator, then use the
    # sign-product eliminant for four square roots adding to zero.
    sq = [w[i] * math.prod(den[j] for j in V if i != j) for i in V]
    u, v, r, s = sq
    poly = sp.Poly(((u+v-r-s)**2 - 4*(u*v+r*s))**2 - 64*u*v*r*s, z,
                   domain=sp.QQ)
    assert poly.sqf_part().degree() == poly.degree()
    assert all(poly.eval(-ki) for ki in k)
    print("  aggregate", T, "square-free circulation degree", poly.degree())
    for sr in poly.nroots(n=75, maxsteps=1000):
        re, im = sr.as_real_imag()
        shift = mp.mpc(str(re), str(im))
        roots = [mp.sqrt(w[i] / (shift + number(k[i]))) for i in V]
        valid = []
        for signs in it.product([-1, 1], repeat=4):
            steps = [a*b for a, b in zip(signs, roots)]
            if abs(sum(steps)) < mp.mpf("1e-45"):
                valid.append(steps)
        assert len(valid) == 2
        for steps in valid:
            yield [number(T) + number(EPS)*sum(steps[:i]) for i in V]


def predictors(C, w):
    if len(C) == 4:
        for T in (Q(5, 5+8), Q(5, 5-8)):
            for points in cycle_predictors(T, w):
                yield dict(enumerate(points))
        return
    a, b = sum(A[i] for i in C), sum(B[i] for i in C)
    first, = [i for i in C if (i-1) % 4 not in C]
    order = [(first+j) % 4 for j in range(len(C))]
    for sg in (-1, 1):
        T = mp.sqrt(a) / (mp.sqrt(a) + sg*mp.sqrt(b))
        p = [A[i] / T**2 - B[i] / (1-T)**2 for i in order]
        k = list(it.accumulate(p))
        lengths = [mp.sqrt(w[i]/c) for i, c in zip(order[:-1], k)]
        for signs in it.product([-1, 1], repeat=len(C)-1):
            t = {first: T}
            for i, sign, length in zip(order, signs, lengths):
                t[(i+1) % 4] = t[i] + sign*number(EPS)*length
            yield t


def approx(t, w):
    F, J = mp.matrix(4, 1), mp.matrix(4)
    for i in V:
        F[i] = A[i]/t[i]**2 - B[i]/(1-t[i])**2
        J[i, i] = -2*A[i]/t[i]**3 - 2*B[i]/(1-t[i])**3
    for i in V:
        j = (i+1) % 4
        d = t[j] - t[i]
        f = w[i]*number(EPS)**2 / d**2
        F[i] -= f
        F[j] += f
        J[i, i] -= 2*f/d
        J[j, j] -= 2*f/d
        J[i, j] += 2*f/d
        J[j, i] += 2*f/d
    return F, J


def refine(candidate, w):
    t = mp.matrix([candidate[i] for i in V])
    for step in range(9):
        F, J = approx(t, w)
        if max(map(abs, F)) < mp.mpf("1e-58"):
            return t, J**-1
        t -= mp.lu_solve(J, F)
    raise ValueError("Newton prediction failed")


class G:
    """Gaussian rationals with the submultiplicative 1-norm."""

    __slots__ = ("x", "y")

    def __init__(self, x=0, y=0):
        self.x, self.y = Q(x), Q(y)

    def norm(self):
        return abs(self.x) + abs(self.y)

    def inv(self):
        d = self.x**2 + self.y**2
        return G(self.x/d, -self.y/d)

    def __add__(self, q):
        if not isinstance(q, G):
            return G(self.x+q, self.y)
        return G(self.x + q.x, self.y + q.y)

    __radd__ = __add__

    def __neg__(self):
        return G(-self.x, -self.y)

    def __sub__(self, q):
        return self + (-q)

    def __rsub__(self, q):
        return -self + q

    def __mul__(self, q):
        if not isinstance(q, G):
            return G(q*self.x, q*self.y)
        return G(self.x*q.x-self.y*q.y, self.x*q.y+self.y*q.x)

    __rmul__ = __mul__


def round_gaussian(z):
    return G(Q(int(mp.nint(mp.re(z)*SCALE)), SCALE),
             Q(int(mp.nint(mp.im(z)*SCALE)), SCALE))


def certify(t, M, w):
    """Contraction on the closed ball about t of radius RADIUS.

    Norm of a vector = max of the complex 1-norms of its entries.
    For d(x)=offset+l.x write alpha = sum |l_i|. A summand
    c/d(x)^2 has second derivative norm bounded on the ball by
    6 |c| alpha^2 (||1/d(t)||/(1-alpha RADIUS ||1/d(t)||))^4.
    """
    t = [round_gaussian(x) for x in t]
    M = [[round_gaussian(M[i, j]) for j in V] for i in V]
    F, J, second = [G() for i in V], [[G() for j in V] for i in V], [Q(0)]*4

    def add_term(row, c, offset, l):
        d = offset + sum(t[k]*v for k, v in l.items())
        r = d.inv()
        F[row] += c*r*r
        for k, v in l.items():
            J[row][k] -= (2*c*v)*r*r*r
        alpha = sum(map(abs, l.values()))
        a = r.norm()
        assert a*RADIUS*alpha < 1
        second[row] += 6*abs(c)*alpha**2*(a/(1-a*RADIUS*alpha))**4

    for i in V:
        add_term(i, A[i], 0, {i: 1})
        add_term(i, -B[i], 1, {i: -1})
        j = (i+1) % 4
        add_term(i, -w[i]*EPS**2, 0, {i: -1, j: 1})
        add_term(j, w[i]*EPS**2, 0, {i: -1, j: 1})
    for i in V:
        # x -> x - M F(x) maps the ball strictly into itself.
        residual = sum(M[i][k]*F[k] for k in V).norm()
        defect = sum((int(i == j) -
                      sum(M[i][k]*J[k][j] for k in V)).norm() for j in V)
        variation = sum(M[i][k].norm()*second[k] for k in V)*RADIUS
        assert residual < RADIUS/2 and defect + variation < Q(1, 2)
    # This proves existence and uniqueness and also invertibility of
    # M times the actual Jacobian at the root, hence a simple root.
    return t


def check(w):
    print("Signed interior coefficients", w, "times", EPS**2)
    centers = []
    for blocks in partitions(V):
        for pieces in it.product(*(predictors(C, w) for C in blocks)):
            candidate = {i: x for part in pieces for i, x in part.items()}
            t, M = refine(candidate, w)
            center = certify(t, M, w)
            for prev in centers:
                assert any((x-y).norm() > 2*RADIUS for x, y in zip(center, prev))
            centers.append(center)
    print("  disjoint simple roots certified directly", len(centers))
    return len(centers)


def strict():
    t = [Q(1, 20), Q(49, 100), Q(51, 100), Q(19, 20)]
    for i in V:
        # For this test use the paper order 1, 2, 3, 4.
        neighbors = ((1, 2), (0, 3), (0, 3), (1, 2))
        r = sum((1 if j < i else -1)/(t[i]-t[j])**2 for j in neighbors[i])
        if i in (0, 2):
            other = t[i]**2*(Q(1, 4)/(1-t[i])**2-r)
        else:
            other = (1-t[i])**2*(Q(1, 4)/t[i]**2+r)
        assert 0 < other < 1
    for m in range(2, 101):
        a = Q(1, 4*m)
        h = (1-2*a)/(m-1)
        assert h > Q(1, 2*m) and 0 < a*a*(Q(1, 4)+1/h**2) < 1
    print("Unit endpoint checks passed for the four-cycle and 99 paths")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    strict()
    assert check((1, 1, -1, -1)) == 216
    assert check((1, 1, -1, -2)) == 224
