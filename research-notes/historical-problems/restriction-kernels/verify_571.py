#!/usr/bin/env python3
"""Independent rational checks for the 571a1 examples. Python standard library only.

This checks the point and square-class certificates and the classification
table, not the descent upper bounds or the modular symbols computed by PARI.
Run in this directory with python3 -I verify_571.py
"""
from fractions import Fraction as Q
from itertools import product, combinations
from math import isqrt, lcm, prod
from pathlib import Path
import json
import re


def check(ok, message):
    if not ok:
        raise ArithmeticError(message)


def ratroot(z):
    z = Q(z)
    if z < 0:
        return None
    t = Q(isqrt(z.numerator), isqrt(z.denominator))
    return t if t*t == z else None


def quartic_roots(a, b, c):
    """Integer roots of x^4 + a x^2 + b x + c, assumed separable."""
    def f(t):
        return ((t*t + a)*t + b)*t + c
    def df(t):
        return (4*t*t + 2*a)*t + b
    p = 2
    while True:
        p += 1
        if any(p % i == 0 for i in range(2, isqrt(p)+1)):
            continue
        residues = [v for v in range(p) if f(v) % p == 0]
        if all(df(v) % p for v in residues):
            break
    # Cauchy's bound and unique Hensel lifting at each simple root.
    bound = 1 + max(abs(a), abs(b), abs(c))
    for v in residues:
        m = p
        while m <= 2*bound:
            m *= m
            v = (v - f(v)*pow(df(v), -1, m)) % m
        if v > m//2:
            v -= m
        if f(v) == 0:
            yield v


class K:
    """Q[rho] for rho^3 = 2 rho^2 + 3716 rho + 84758."""
    __slots__ = ("a", "b", "c")

    def __init__(self, a=0, b=0, c=0):
        self.a, self.b, self.c = Q(a), Q(b), Q(c)

    def __eq__(self, other):
        if not isinstance(other, K):
            return self.a == other and not self.b and not self.c
        return (self.a, self.b, self.c) == (other.a, other.b, other.c)

    def __neg__(self):
        return K(-self.a, -self.b, -self.c)

    def __add__(self, other):
        z = other if isinstance(other, K) else K(other)
        return K(self.a+z.a, self.b+z.b, self.c+z.c)

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return other + (-self)

    def __mul__(self, other):
        if not isinstance(other, K):
            return K(self.a*other, self.b*other, self.c*other)
        u, v, w = self.a, self.b, self.c
        a, b, c = other.a, other.b, other.c
        r = w*c
        t = w*b + v*c + 2*r
        return K(u*a + 84758*t,
                 u*b + v*a + 3716*t + 84758*r,
                 u*c + v*b + w*a + 2*t + 3716*r)

    __rmul__ = __mul__

    def trace(self):
        return 3*self.a + 2*self.b + 7436*self.c

    def adjoint(self):
        t = self.trace()
        s = (t*t - (self*self).trace())/2
        w = self*(self-t) + s
        return w, (self*w).a

    def __truediv__(self, other):
        if isinstance(other, K):
            w, n = other.adjoint()
            return (self*w)/n
        return self * (Q(1)/other)

    def sqrt(self):
        if self.b == self.c == 0:
            z = ratroot(self.a)
            return K(z) if z is not None else None
        # A square has a root y of nonnegative norm. Scale the argument
        # by a rational square so y is integral and its trace t is integral.
        h = lcm(self.a.denominator, self.b.denominator, self.c.denominator)
        z = self*(h*h)
        T = z.trace()
        U = (T*T - (z*z).trace())/2
        n = ratroot(z.adjoint()[1])
        if n is None:
            return None
        check(all(x.denominator == 1 for x in (T, U, n)), "integrality")
        # s_2(y) = (t^2-T)/2 and U = s_2(y)^2 - 2tn. The four
        # formal traces from the conjugate square roots are distinct
        # since the three conjugates of z are distinct and nonzero.
        for t in quartic_roots(int(-2*T), int(-8*n), int(T*T - 4*U)):
            y = (t*z + n)/(z + (t*t-T)/2)
            if y*y == z:
                return y/h
        return None


THETA = K(0, Q(1, 2))
A = 190 + 11*THETA
B = 69 + 4*THETA
C = A*B


def disc(d):
    return d if d % 4 == 1 else 4*d


def twist_eq(x, D):
    return x*x*x - D*x*x - 929*D*D*x - Q(42379, 4)*D**3


def read_gp_table(gp):
    # Parse only the two literal arrays. No part of the GP file is executed.
    text = Path(__file__).with_name(gp).read_text(encoding="utf-8")
    def array(name):
        data = text.split("\n"+name+"=", 1)[1].split(";", 1)[0]
        return json.loads(re.sub(r"(-?\d+/\d+)", r'"\1"', data))
    return array("coordinates"), array("rows")


def span(V):
    products = [K(1)]
    for v in V:
        products += [u*v for u in products]
    return products


def testing_plane(V):
    W = span(V)
    found = [i for i, t in enumerate((A, B, C), 1)
             if any((t*u).sqrt() is not None for u in W)]
    check(len(found) != 2, "subspace test")
    return 4 if len(found) == 3 else sum(found)


def biquadratics():
    check(twist_eq(THETA, 1) == 0, "root")
    check(all(t.sqrt() is None for t in (A, B, C)), "label independence")
    coords, rows = read_gp_table("plane-check.gp")
    vectors = {}
    singles = {}
    for d, xs in coords:
        check(d not in vectors and d not in (0, 1), "parameter")
        check(all(d % (h*h) for h in range(2, isqrt(abs(d))+1)), "squarefree")
        V = []
        for x in map(Q, xs):
            check(ratroot(twist_eq(x, disc(d))) is not None, "point")
            V.append(x - disc(d)*THETA)
        check(all(z.sqrt() is None for z in span(V)[1:]), "dependence")
        vectors[d] = V
        singles[d] = testing_plane(V)
    seen = set()
    for (a, b, c, t), ds in rows:
        check(len(set(ds)) == 3 and ratroot(prod(ds)) is not None, "fields")
        check([singles[d] for d in ds] == [a, b, c], "single")
        check(testing_plane(sum([vectors[d] for d in ds], [])) == t, "sum")
        seen.add((a, b, c, t))
    subs = [{0}, {0, 1}, {0, 2}, {0, 3}, {0, 1, 2, 3}]
    ordered = []
    for I in product(range(5), repeat=3):
        if 0 not in I and not any(I.count(j) >= 2 for j in (1, 2, 3)):
            continue
        for t, top in enumerate(subs):
            if all(subs[j] <= top for j in I):
                ordered.append((*sorted(I), t))
    check(set(ordered) == seen and len(seen) == len(rows) == 40, "coverage")
    check(len(ordered) == 116 and len(vectors) == 70, "totals")
    print("Biquadratic checks passed for 70 twists, 40 rows, 116 ordered diagrams.")


# Pairs (a,b) represent a+b*sqrt(3451). Allow cubic coefficients.
def mul(z, w):
    a, b = z
    c, d = w
    return (a*c + 3451*b*d, a*d + b*c)


def add(*xs):
    return tuple(map(sum, zip(*xs)))


def scale(q, z):
    return tuple(x*q for x in z)


POINTS = {
    -17: Q(4828871662584541, 4112082341929),
    -203: Q(321661, 4),
    -1099: Q(3403576, 361),
    -77401: Q(1769511693509937312438695293, 331032445907799179041),
    -1351: Q(11292733, 484),
    -95149: Q(171988385954592733, 26171797729)
}

HALVES = {
    1: (Q(-3869134957, 233998209), Q(2027827, 467996418)),
    157: (Q(-210185341161481, 13244617591357), Q(345691644349, 13244617591357)),
    193: (Q(149, 121), Q(1337, 4246))
}

ROOTS = {
    157: (
        K(6*563495025160011, 2*25473458452687, -1361386821053)/17771993412,
        K(-6*9472942666029, -4*211389805231, 23143713415)/17771993412),
    193: (
        K(6*12394277329, 2*485029601, -34200719)/673068,
        K(6*258134607, 2*15423011, -4*101093)/673068)
}


def twist_point(d):
    D, X = disc(d), POINTS[d]
    Y = ratroot(twist_eq(X, D))
    check(Y is not None and Y != 0, "twist ordinate")
    check(((X-D*THETA)*C).sqrt() is not None, "class C")
    x, y = X/D, Y/(D*d*isqrt(D//d))
    check(d*y*y == twist_eq(x, 1), "untwisted point")
    return x, y


def half(p):
    d, e = (-17, -203) if p == 1 else (-7*p, -493*p)
    x, u = twist_point(d)
    y, v = twist_point(e)
    check(x != y and d*e == 3451*p*p, "pair")
    # x-coordinate of the sum, choosing sqrt(d)*sqrt(e) = p*sqrt(3451).
    xsum = ((d*u*u + e*v*v)/(x-y)**2 + 1-x-y, -2*p*u*v/(x-y)**2)
    # Verify the claimed half by the doubling formula, without extracting
    # a square root of its y-coordinate. The sign is immaterial.
    z = HALVES[p]
    zz = mul(z, z)
    f = add(mul(z, zz), scale(-1, zz), scale(-929, z), (Q(-42379, 4), 0))
    df = add(scale(3, zz), scale(-2, z), (-929, 0))
    check(f != (0, 0) and mul(df, df) ==
          scale(4, mul(f, add(xsum, (-1, 0), scale(2, z)))), "doubling")
    return (z[0] - THETA, K(z[1]))


def triquadratics():
    w = half(1)
    for p in (157, 193):
        # The four negative characters form the same affine plane
        # under the indicated identification. Their only nonempty
        # product which is a square uses all four.
        ds = [-17, -203, -7*p, -493*p]
        check(all(ratroot(prod(c)) is None for i in (1, 2, 3)
                  for c in combinations(ds, i)), "proper relation")
        check(ratroot(prod(ds)) == 3451*p, "unique relation")
        z = mul(w, half(p))
        factor = K(1) if p == 157 else A
        check(mul(ROOTS[p], ROOTS[p]) == scale(119*p*factor, z),
              "half-sum square identity")
        print("Degree eight, p =", p, "and half-sum class", "0" if p == 157 else "A")


if __name__ == "__main__":
    biquadratics()
    triquadratics()
