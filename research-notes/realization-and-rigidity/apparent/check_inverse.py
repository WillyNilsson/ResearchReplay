"""Exact coefficient checks for InverseData.tex. Requires SymPy."""
from itertools import product
import sympy as m

X, G, P, Y, k = m.symbols('X G P Y k')
U = X-P
T = X**2+P*X+P**2-G/4
polys = [Y+2*k*U, (2*X+P)*U-T+k*Y, (2*X+P)*Y-2*k*T]
A = m.Matrix([[f.expand().coeff(X, i) for f in polys] for i in range(3)])
assert m.expand(A.det() - 2*((G-12*P**2)*k**2+6*P*Y*k-Y**2+2*Y*k**3)) == 0
print("Two pairs, determinant =", m.factor(A.det()))


def form(k, p, y, g):
    return -(g-12*p**2)*k**2 - 6*p*y*k + y**2 + 2*y*k**3


q, u, w, v, d = m.symbols("q u w v d")
K = (1+u)/(1-u) + 2*sum(
    q**r/(1-q**r)*(u**r-u**(-r)) for r in range(1, 3))
P = -2*u*K.diff(u)-(1-24*q-72*q**2)/3
Y = 2*u*P.diff(u)
G = m.Rational(4, 3)*(1+240*q+2160*q**2)
F = form(K, P, Y, G)
assert m.factor(F.subs(q, 0)) == 0
assert m.factor(F.diff(q).subs(q, 0)-64*(u+1)**2/u) == 0
assert m.factor(F.diff(q, 2).subs(q, 0)/2/F.diff(q).subs(q, 0)-6*(u+1/u)) == 0
Fmid = form(v+2*w, -m.Rational(1, 3)-4*w, -8*w, m.Rational(4, 3))
assert Fmid.subs(w, 0) == 0
assert m.expand(Fmid.expand().coeff(w, 1)+16*v*(v-1)**2) == 0


def specialize(a, b, d, n):
    def truncate(f):
        return f.subs({q: w**a, u: d*w**b}).series(w, 0, n).removeO()
    k, p, y, g = map(truncate, (K, P, Y, G))
    return m.series(form(k-m.Rational(2*b, a), p, y, g), w, 0, n).removeO().expand()


Fhalf = specialize(2, 1, d, 3)
assert m.factor(Fhalf-32*(d-1/d)**2*w**2) == 0
print("All three cusp expansions verified")
values = [-6]  # 6 times the sum over primitive fifth roots
for b in (1, 2):
    f = specialize(5, b, 1, b+6)
    assert f.as_leading_term(w) == f.coeff(w, b)*w**b
    h = m.expand(f/w**b/f.coeff(w, b)-1)
    term = sum((-1)**(j+1)*m.expand(h**j).coeff(w, 5)/j for j in range(1, 6))
    values.append(5*term)
    print("b =", b, "normalized =", h+1)
print("Log coefficients", values)
assert values[1:] == [m.Rational(50882, 243), m.Rational(486231, 1024)]
j0 = 744-24*6-sum(values)
assert j0 == -m.Rational(19465109, 248832)
print("Order-five j =", j0)

# Three pairs. Off-diagonal entries replace single mixed monomials.
a, b, c, g, h, t = m.symbols("a b c g h t")
G = 4*X**3-g*X-h
W = ((a+b*X)**2-c**2*G+c*((a+b*X)*m.diff(G, X)/2-b*G)).expand()
monomials = (a*a, b*b, c*c, a*b, a*c, b*c)
A = m.Matrix([[W.coeff(X, i).coeff(v) for v in monomials] for i in range(4)])
P = m.Matrix([[g/2, 0, 1], [0, -6, 0], [1, 0, 0]])
Q = m.Matrix([[-3*h/2, -g/2, 0], [-g/2, 0, 1], [0, 1, m.Rational(1, 2)]])


def image(M):
    entries = m.Matrix([M[0, 0], M[1, 1], M[2, 2], M[0, 1], M[0, 2], M[1, 2]])
    return m.factor(sum(x*X**i for i, x in enumerate(A*entries)))


assert A[:, [0, 3, 1, 2]].det() == -8
assert image(P) == image(Q) == 0
D = m.discriminant((P+t*Q).det(), t)
delta = g**3-27*h**2
assert m.expand(16*D + 27*delta*(g**2+24*g-48*h-48)) == 0
H = image(Q*P.inv()*Q)
expected = ((12*g-16)*X**3+(24*g+108*h)*X**2
            +(9*g**2+4*g+72*h)*X+2*g**2+6*g*h+4*h)
assert m.expand(24*H+expected) == 0
disc = m.discriminant(H, X)
tail = 729*g**3-1620*g**2-3888*g*h-720*g-23328*h**2-8640*h+64
assert m.expand(20736*disc+(3*g-4)*delta*tail) == 0
res = m.resultant(G, H, X)
assert m.expand(54*res-delta**2*(18*g-27*h-32)) == 0
print("Three pairs, pencil discriminant =", m.factor(D))
print("Triple polynomial =", H)
print("Triple discriminant =", m.factor(disc))
print("Triple resultant =", m.factor(res))

# Exact sign recursion including the independent start at m=3.
coeffs = [1]*3
target = 1
for n in range(3, 17):
    if n == 4:
        coeffs, target = [1]*4, 2
    elif n > 4:
        total = sum(map(abs, coeffs))
        new = -int(m.sign(target))*((total+abs(target))//2)
        coeffs.append(new)
        target += new
    rows = [s for s in product((1, -1), repeat=n)
            if sum(x*y for x, y in zip(s, coeffs)) == target]
    assert len(rows) == n
    det = m.Matrix(rows).det()
    assert det != 0
    print("m =", n, "target =", target, "lifts =", len(rows), "abs(det) =", abs(det))
