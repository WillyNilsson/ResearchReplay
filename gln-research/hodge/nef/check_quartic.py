"""Exact check of the fourfold example in estimates.md. Requires SymPy."""
from sympy import Matrix, Rational, expand, factor, limit, sqrt, symbols, simplify

a, b, e, u, v, t = symbols("a b epsilon u v t")


def degree(f):
    """Integral in R[a,b]/(a^2,b^4) with deg(ab^3)=1."""
    return expand(f).coeff(a, 1).coeff(b, 3)


def gram(w, h):
    c = degree(w * h**2)
    assert c != 0
    return Matrix([[factor(2*degree(w*h*x)*degree(w*h*y)/c - degree(w*x*y))
                    for y in (a, b)] for x in (a, b)])


h = a + b
q = gram(h**2, h)
p = gram(b**2, h)
assert q == Matrix([[1, 1], [1, 5]]) * Rational(1, 2)
assert p == Matrix.eye(2)
assert expand((p - t*q).det()) == t**2 - 3*t + 1
X, Y = a + e*b, b + e*a
H = X + Y
V = u*X + v*Y
P = v*Y**2 + (u - v)*X*Y
assert expand(H*P - Y**2*V - X**2*(u-v)*Y) == 0
deficit = 2*degree(P*H**2)**2 / degree(H**4) - degree(P**2)


def cost(w, x):
    return factor(2*degree(w*H*x)**2 / degree(w*H**2) - degree(w*x**2))


q1 = cost(Y**2, V)
q2 = cost(X**2, (u-v)*Y)
assert simplify(limit(q1, e, 0) - u**2 - v**2) == 0
assert limit(q2, e, 0) == 0
best = limit(deficit / q1, e, 0).subs({u: 1, v: -2 - sqrt(5)})
assert simplify(best - (3+sqrt(5))/2) == 0
print("Verified both Gram matrices, the polynomial identity and the sharp limiting ratio.")
