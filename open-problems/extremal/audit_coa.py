"""Independent rational certificate using homogeneous substitutions and interpolation."""
from fractions import Fraction as R
from itertools import product
from math import comb
from functools import lru_cache
import sympy as sp

@lru_cache(None)
def inverse(n):
    M=sp.Matrix([[a**b for b in range(n+1)] for a in range(n+1)]).inv()
    return [[R(int(w.p),int(w.q)) for w in row] for row in M.tolist()]

def verify(f,ns):
    def hom(t):
        result=f(*[R(w,1+w) for w in t])
        for w,n in zip(t,ns):
            result*=(1+w)**n
        return result
    coeff={t:hom(t) for t in product(*[range(n+1) for n in ns])}
    for i,n in enumerate(ns):
        M=inverse(n)
        coeff={t:sum(c*coeff[t[:i]+(j,)+t[i+1:]] for j,c in enumerate(M[t[i]]) if c) for t in coeff}
    probe=(20,21,22)[:len(ns)]
    def mon(k):
        a=1
        for w,n in zip(probe,k):
            a*=w**n
        return a
    assert sum(c*mon(t) for t,c in coeff.items()) == hom(probe)
    assert min(coeff.values())>=0
    assert min(c for t,c in coeff.items() if t[0]==ns[0])>0
    return sum(c==0 for c in coeff.values())

@lru_cache(None)
def Hbound(s):
    z=s*s/2
    return R(11,28)-s**3*R(7071,20000)*sum(z**i*comb(2*i,i)/4**i/(2*i+3) for i in range(7))

for A,B in [(R(17,20),1),(1,R(7,10))]:
    count=0
    for i,j in product(range(32),range(16)):
        def f(x,y):
            W,s=A*(i+x)/32,B*(j+y)/16
            T=1-W
            return 1-4*W*(T*T+(2*W*T+W*W*s)*Hbound(s))
        count+=verify(f,(3,16))
    print(A,B,count,flush=True)
for reg,r in product(range(3),(R(0),R(3,17))):
    def f(x,y,z):
        W=1/(1+r); T=1-W
        s=1-x/4 if reg<2 else R(3,4)-x/20
        c=(1-s)*z
        d=[(1-s)*y,(1-s)*(1-y)+(s-2*c)*y,(s-2*c)*y][reg]
        a=(s+d)/2;b=s-a
        u=s-(b-c)*(1-2*T/(W*s))
        Q=a*s/(2*s-1)-a*a/s
        k=1-2*(a*a+b*b+c*c)
        J=(1+k)/4-k*k/8+k*k*k/24
        P=1-4*W*(T*T+(2*W*T+W*W*u)*J+W*W*(s-u)*s*Q)
        return s*(2*s-1)*P/W**3
    cnt=verify(f,(9,7,7))
    print(reg+1,r,cnt,flush=True)
