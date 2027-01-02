"""Exact checks for the complex exceptional fiber in the appendix."""
import sympy as m

X, Y, d, g, h, eta, b, x = m.symbols("X Y d g2 g3 eta1 b x")
# The explicit eigenfunction in the square lattice.
f = -Y/2-d*X+d**3/3


def D(p):
    return Y*m.diff(p, X)+(6*X**2-g/2)*m.diff(p, Y)+d*p


res = m.expand(D(D(f))-(5*d**2+12*X)*f)
assert res.subs(g, 4*d**4/3).expand() == 0
print("Residual without the common exponential:", m.factor(res))

# Laurent expansion through the constant term. Write s for the
# parameter with b=2*pi*i*s and x=t+s*tau for the local coordinate.
P = x**(-2)+g*x**2/20+h*x**4/28
Q = m.diff(P, x)
Z = x**(-1)+b-eta*x-g*x**3/60-h*x**5/140
W = (Z**6-15*P*Z**4-20*Q*Z**3+(27*g/4-45*P**2)*Z**2
     -12*P*Q*Z-5*Q**2/4).expand()
assert all(W.coeff(x, i) == 0 for i in range(-6, -1))
A = W.coeff(x, -1)
B = W.coeff(x, 0)
assert m.expand(A - 3*b*(4*b**4-3*g)/2) == 0
assert m.expand(B - (4*b**6-120*b**4*eta-33*b**2*g+18*eta*g-27*h)/4) == 0
print("Pole coefficient:", m.factor(A))
print("Constant coefficient:", B)
# At tau=i we have g3=0 and g2'=(2i/pi)*eta1*g2.
vary = m.diff(A, g)*(2*m.I/m.pi)*eta*g*(2*m.pi*m.I)/b
value = (B+vary).subs({g: 4*d**4/3, h: 0, b: -d}).expand()
assert value == -10*d**6
print("Limit at fixed t,s and tau tending to i:", value)

# Cauchy-matrix sums occurring in the leading coefficient.
for n in range(1, 25):
    I = list(range(n-1, -1, -2))
    H = m.Matrix([[m.Rational(1, i+j+1) for i in I] for j in I])
    assert sum(H.inv()) == n*(n+1)//2
print("Cauchy sums verified through n=24")
