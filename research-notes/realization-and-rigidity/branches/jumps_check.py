"""Symbolic checks of the elliptic Fricke identities. Requires SymPy."""
import sympy as sp

x, y, z, b, d, a, c, P, D = sp.symbols("x y z b d a c P D")
A, B, C, F = sp.symbols("A B C F")
Q = y*y-4
phi = x*x+y*y+z*z-x*y*z+a*x+d*y+c*z+D-4
x0, z0 = (2*a+y*c)/Q, (y*a+2*c)/Q
H = 1+(d*y+D)/Q+(a*a+c*c+y*a*c)/Q**2
X, Z = sp.symbols("X Z")
centered = phi.subs({x: x0+X, z: z0+Z}, simultaneous=True)
assert sp.cancel(centered-(X*X+Z*Z-y*X*Z+Q*H)) == 0

u, v = sp.symbols("u v")
doubled = b+1/b
assert sp.cancel(((X*X+Z*Z-y*X*Z)+Q*u*v).subs(
    {X: u+v, Z: b*u+v/b, y: doubled})) == 0
print("Conic center and product identity passed")

pairs = {d: A*B+C*F, a: A*C+B*F, c: A*F+B*C,
         D: A*A+B*B+C*C+F*F+A*B*C*F}
def separation(p, q):
    return y*y+p*q*y+p*p+q*q-4
assert sp.cancel((Q**2*H).subs(pairs)-separation(A, B)*separation(C, F)) == 0
print("Factorization into two separating pairs passed")

# In the length direction b=1/r use the defining log derivative
# recursively to read the first four logarithm coefficients.
r = sp.symbols("r")
h = sp.series(H.subs(y, r+1/r), r, 0, 5).removeO().expand()
ell = [0]
for m in range(1, 5):
    ell.append(sp.expand(h.coeff(r, m) -
               sum(j*ell[j]*h.coeff(r, m-j) for j in range(1, m))/m))
assert ell[1] == d
assert sp.expand(ell[2]-D+d*d/2) == 0
assert sp.expand(ell[3].subs({d: 0, D: 0})-a*c) == 0
assert sp.expand(ell[4].subs({d: 0, D: 0, a: 0})-c*c) == 0
print("First active coefficients, with predecessors set to zero:",
      d, D, a*c, c**2)

# A folded presentation: U=2W and a single active class along U.
# Here the collinear primitive W has all linear coefficients zero.
def conic(first, second, third, fourth, t):
    return H.subs({a: first, d: second, c: third, D: fourth, y: t})
Hsmall = conic(0, 0, 0, P, b+1/b)
Hlarge = conic(0, P, 0, 2*P, b*b+1/(b*b))
assert sp.cancel(Hsmall-Hlarge) == 0
print("Folded multiplier identity H_U(b^-2) = H_W(b^-1) passed")

