"""Exact finite algebra checks for branches.tex. Needs Python 3 and SymPy."""
from fractions import Fraction as F
from functools import lru_cache
from math import gcd
import sympy as sp

x, y, z, p, q, r, d, alpha = sp.symbols("x y z p q r d alpha")
a = x**2 - 4
R = 2*z - x*y + r
U = a*y - x*r - 2*q
Phi = x*x + y*y + z*z - x*y*z + p*x + q*y + r*z + d - 4
H = 1 + (p*x + d)/a + (q*q + r*r + x*q*r)/a**2
N = U + alpha*R
assert sp.cancel(U**2 - a*R**2 - 4*a**2*H + 4*a*Phi) == 0
# R d_y log N = alpha on the conic.
assert sp.expand(sp.expand(R*sp.diff(N, y) - sp.diff(Phi, y)*sp.diff(N, z)
                  - alpha*N).subs(alpha**2,a)) == 0
print("Conic product and logarithmic derivative identities OK")

A, u, v, h, w, c, f = sp.symbols("A u v h w c f")
k0, k1, k2, k3, q0, q1, q2, q3 = js = sp.symbols("k0:4 q0:4")

def act(V, g):
    return sum(a*sp.diff(g, var) for a, var in zip(V, js))

def calc(u, v, c):
    def prolong(g):
        return act([k1,k2,k3,0,q1,q2,q3,0],g) - (u*A + v*q1)*g
    def rows(g):
        return (g, prolong(g), prolong(prolong(g)), 0)
    return rows(-v*k1*c/A) + rows(-(u + v*q1/A)*c)

V, W, C = calc(u,v,c), calc(h,w,f), calc(u+h,v+w,c*f)
for j in (0,1,4,5):
    bracket = act(V,W[j]) - act(W,V[j])
    assert sp.cancel(bracket - w*V[4]*W[j] + v*W[4]*V[j]
                     - (u*w-v*h)*C[j]) == 0
# delta G and delta Q are tau and P gradients of the potential
# c exp(-u A (P'-P)-v (Q'-Q))/A. Use Q_tau=A K K_P.
assert sp.cancel(A*k0*V[0]+v*c*(A*k0*k1)/A) == 0
assert sp.cancel(V[4]+c*(u*A+v*q1)/A) == 0
print("Canceled bracket on K,Q and first P jets, inverse gradient OK")

# Interpolation in each primitive parity class tests the finite
# spanning assertion for the potential before the change of chart.
for parity in ((0,1),(1,0),(1,1)):
    pts = [(u,v) for u in range(-9,10) for v in range(-9,10)
           if (u%2,v%2) == parity and gcd(u,v) == 1]
    cols = [(a,d-a) for d in range(1,7) for a in range(d+1)]
    matrix = sp.Matrix([[u**a*v**b for a,b in cols] for u,v in pts])
    rank = matrix.to_DM().rank()
    assert rank == len(cols)
    print("Primitive parity",parity, "through degree 6, rank",rank)

# Laurent polynomials in T=b^N with rational coefficients.
def add(*fs):
    S = {}
    for g in fs:
        for i,j in g.items():
            S[i] = S.get(i,0)+j
    return {i:j for i,j in S.items() if j}

def neg(g):
    return {i:-j for i,j in g.items()}

def mul(g,h):
    return add(*({i+j:x*y for j,y in h.items()} for i,x in g.items()))

b = F(5,2)
x = b + 1/b
a = x*x-4
p,q,r,d = 2,-3,7,5
H = 1 + (p*x+d)/a + (q*q+r*r+x*q*r)/a**2
ap = F(7)
am = H/ap
def par(i,j=1):
    return p if j%2==0 else (r if i%2 else q)

# For the varying shifted basis the parity of the second vector
# depends on N. Test both separately.
for parity in (0,1):
    @lru_cache(None)
    def X(i,j):
        if j<0:
            return X(-i,-j)
        if j==0:
            return {0:b**i + b**(-i)}
        if j==1:
            y0 = (2*par(i+parity)+x*par(i+parity+1))/a
            return {1:b**i*ap, 0:y0, -1:b**(-i)*am}
        g = gcd(i,j)
        if g>1:
            u,v = i//g,j//g
            return add(mul(X(u,v),X(i-u,j-v)),neg(X(i-2*u,j-2*v)))
        v = pow(i,-1,j)
        u = (v*i-1)//j
        return add(mul(X(u,v),X(i-u,j-v)),neg(X(i-2*u,j-2*v)),
                   {0:-par(i+parity*j,j)})
    for i in range(-13,14):
        assert add(X(i+1,1), X(i-1,1), neg(mul(X(1,0),X(i,1))),
                   {0:par(i+parity+1)}) == {}
        for j in range(1,17):
            t = X(i,j)
            assert max(t)==j and t[j] == b**i * ap**j
    print("Farey limit, N mod 2 =",parity,"verified for 432 directions")
