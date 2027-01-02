"""Lamé determinants from the logarithm of the Kronecker function.

Requires SymPy. Carries out the calculation in the
function field Y^2=4*X^3-g2*X-g3. Output lists coefficients by Z-degree.
"""
import sympy as m
from math import factorial

Z, X, Y, g2, g3 = m.symbols("Z X Y g2 g3")
curve = 4*X**3-g2*X-g3


def reduce_y(expr):
    p = m.Poly(expr, Y)
    return m.expand(sum(a*curve**(k//2)*Y**(k%2) for (k,), a in p.terms()))


def derivative(expr):
    return reduce_y(Y*m.diff(expr, X)+(6*X**2-g2/2)*m.diff(expr, Y))


def moments(high):
    # wp(z)=1/z^2+sum a[j] z^(2*j).  Use wp''=6wp^2-g2/2.
    a = {1: g2/20, 2: g3/28}
    for j in range(3, high//2+2):
        a[j] = m.cancel(6*sum(a[i]*a[j-1-i] for i in range(1, j-1))
                        / ((2*j)*(2*j-1)-12))
    # Logarithmic derivative of z F(z)
    p = X
    log_deriv = [-Z]
    for k in range(1, high+1):
        term = (-1)**k*p/factorial(k)
        if k % 2 == 1 and k >= 3:
            term += a[(k-1)//2]/k
        log_deriv.append(term)
        p = derivative(p)
    h = [m.Integer(1)]
    for j in range(1, high+2):
        h.append(reduce_y(sum(log_deriv[k]*h[j-k-1] for k in range(j))/j))
    return {i: factorial(i)*h[i+1] for i in range(0, high+1, 2)}


def hankel(n, f):
    I = list(range(1-n % 2, n, 2))
    H = m.Matrix([[f[i+j] for i in I] for j in I])
    L = m.Matrix([[-m.Rational(1, i+j+1) for i in I] for j in I])
    return reduce_y(H.det(method='berkowitz')/L.det())


def test(nmax=6):
    vals = moments(2*nmax-2)
    for n in range(1, nmax+1):
        W = hankel(n, vals)
        if n == 1:
            assert W == Z
        if n == 2:
            assert W == Z**3-3*X*Z-Y
        if n == 3:
            assert W == reduce_y(Z**6-15*X*Z**4-20*Y*Z**3+(27*g2/4-45*X**2)*Z**2
                                 -12*X*Y*Z-5*Y**2/4)
        weight = n*(n+1)//2
        poly = m.Poly(W, Z)
        assert poly.LC() == 1 and poly.degree() == weight
        for powers in m.Poly(W, Z, X, Y, g2, g3).monoms():
            assert sum(k*w for k, w in zip(powers, (1, 2, 3, 4, 6))) == weight
        print("n =", n, "weight =", weight)
        for (k,), coeff in poly.terms():
            print("  [Z^%d]" % k, m.factor(coeff))


if __name__ == "__main__":
    test()
