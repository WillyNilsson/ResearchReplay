"""Exact checks for Section 6 of spectra.tex. Requires SymPy.

The conic parametrizations are rational identities. This does not verify
the analytic counting or the classification of all exceptional pairs.
"""
import sympy as sp

x, t = sp.symbols("x t")


def equal(left, right):
    assert sp.cancel(left-right) == 0, (left, right)


def e0(z):
    return z**3-z


def star(z):
    return z**3-6*z**2+z


def phi(z):
    return z*(z+1)/(z-1)


def dual(z):
    return (z-1)**2/(4*z)


def translations(z):
    return z, -1/z, (z+1)/(z-1), (1-z)/(z+1)


equal(e0(t)*(1-2/(t-1)**2)**2, star(phi(t)))
equal(star(x)*((1-1/x**2)/8)**2, e0(dual(x)))
equal(dual(phi(t)), (t*t+1)**2/(4*e0(t)))
equal(phi(dual(x)), (x*x-1)**2/(4*star(x)))
equal(dual(1/x), dual(x))
# j for the model y^2 = x^3 + a x^2 + b x.
a, b = sp.Integer(-6), sp.Integer(1)
equal(256*(a*a-3*b)**3/(b*b*(a*a-4*b)), 287496)

u = dual(x)
forms = (x*x-6*x+1, x, 2*(x*x-6*x+1), 2*x)
factors = ((x-1)/(4*x), (x+1)/(2*x*u),
           (x-1)/(4*x*(u+1)), (x+1)/(2*x*(1-u)))
parameters = ((6+2*t)/(1-t*t), t*t, (8*t+16)/(2-t*t)-1, t*t/2)
lifts = (1+t*parameters[0], t, 4+t*(parameters[2]+1), t)
for j, c in enumerate(translations(-u)):
    equal(c*(c+1), forms[j]*factors[j]**2)
    X, W = parameters[j], lifts[j]
    equal(W**2, forms[j].subs(x, X))
    num, den = sp.fraction(sp.cancel(X))
    assert max(sp.degree(num, t), sp.degree(den, t)) == 2
    U = sp.cancel(c.subs(x, X))
    Y = sp.cancel(1+2*U+2*W*factors[j].subs(x, X))
    equal(dual(Y), U)
    equal(dual(1/Y), U)
    assert sp.cancel(Y-X) != 0 and sp.cancel(Y*X-1) != 0
    print("Row", j+1, "x =", sp.factor(X), "y =", sp.factor(Y))

# One explicit height level, with two distinct orbits under reciprocation.
s = sp.Rational
assert star(4) == -28 and star(9) == 7*6**2
equal(dual(s(4)), s(9, 16))
equal(dual(s(9)), s(16, 9))
equal(s(6, 8)*(1-s(1, 81)), s(20, 27))
equal(7*s(16, 9), s(112, 9))
equal(49*s(20, 27), s(980, 27))
equal(s(980, 27)**2, s(112, 9)**3-49*s(112, 9))
print("Verified isogenies, conics and the example at 4 and 9.")
