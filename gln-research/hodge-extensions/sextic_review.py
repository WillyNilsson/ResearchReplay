"""Small independent consistency checks for sextic.tex and mixed.tex.

No geometric or Hodge-theoretic verification is claimed by this program.
Python 3 only.
"""
from itertools import product
from math import gcd


def dim(N,weights,m):
    r=[a*m%N for a in weights]
    assert all(r) and sum(r)%N==0
    return sum(r)//N-1


for N,l,a,R in [(14,7,5,(1,9,11)), (9,3,4,(1,4,7))]:
    A=[1,1,1,1,N-4]
    B=[l,1,N-l-1]
    aa = [(a*v)%N for v in R]
    ds = [dim(N,A,v) for v in aa]
    ts = [dim(N,B,-v) for v in aa]
    assert ds==([1,0,3] if N==14 else [1,3,0])
    assert ts==([1,1,0] if N==14 else [1,0,1])
    print("new labels in old numbering", N,aa,"W0",ds,"L",ts)
    # Check holomorphic dimensions and pole orders on A and B directly,
    # including nontrivial inertia at infinity.
    # x^k dx/a^v at infinity of a^N=f(x), f of degree 4.
    def hA(v):
        g=gcd(N,4)
        return sum(4*v-N*(k+1)>=g for k in range(4))
    # t^k dt/v^j at zero and infinity for v^N=t^l(t-1).
    def hB(j):
        return sum((k+1)*N-l*j>=gcd(l,N) and j*(l+1)-N*(k+1)>=gcd(N,l+1)
                   for k in range(10))
    for j in range(1,N):
        if gcd(j,N)==1:
            assert hA(j)==dim(N,A,j)
            assert hB(j)==dim(N,B,j)
    # Birational models of the fixed curves as identities in monomial
    # exponents after v^N=t^l(t-1).  U=t/v^(N/l); V=t^4/v^7 or t/v^2.
    def red(t,v):
        b,c=divmod(v,N)
        return (t+l*b,c,b)
    if N==14:
        assert red(7,-14)==(0,0,-1)
        assert red(8,-14)==(1,0,-1)
        # v = V / U^4.
        assert red(4-4,-7+8)==(0,1,0)
    else:
        assert red(3,-9)==(0,0,-1)
        assert red(4,-9)==(1,0,-1)
        # v=V/U.
        assert red(1-1,-2+3)==(0,1,0)
    print("primitive order and fixed-curve checks",N,"OK")


def value(x,y,a,b):
    return max(a[j]+b[k]+abs(x[j]+y[k]) for j,k in product(range(3),repeat=2))


def test_balancing(x,y,a,b):
    D=value(x,y,a,b)
    A=[max(a[j]+s*x[j] for j in range(3)) for s in [1,-1]]
    B=[max(b[j]+s*y[j] for j in range(3)) for s in [1,-1]]
    m,n=sorted(((A[1]-A[0])//2,(B[0]-B[1])//2))
    for t in range(m,n+1):
        p=[a[j]+abs(x[j]+t) for j in range(3)]
        q=[b[k]+abs(y[k]-t) for k in range(3)]
        assert max(p)+max(q)==D
        assert len({z%2 for z in p})==len({z%2 for z in q})==1


n=0
for ix,iy in product(range(2),repeat=2):
    for x,y in product(product(range(-2,3),repeat=3), repeat=2):
        a=[(ix-z)%2 + (0 if j==2 else 2) for j,z in enumerate(x)]
        b=[(iy-z)%2 + (0 if j==1 else 2) for j,z in enumerate(y)]
        test_balancing(x,y,a,b)
        n+=1
print("shared-character balancing checks",n)

# Failure of extending that balancing argument naively.
A=[(1,1),(-1,-1),(1,1)]
B=[(1,-1),(-1,1),(1,-1)]
def r(a,b):
    return abs(a[0]+b[0])+abs(a[1]+b[1])
D=max(r(a,b) for a,b in product(A,B))
best=min(max(r(a,(i,j)) for a in A)+max(r(b,(-i,-j)) for b in B)
         for i,j in product(range(-4,5),repeat=2))
assert (D,best)==(2,4)
print("two shared characters, level and minimum shifted cost",D,best)

# Explicit quaternions in the assessment.  Exact norm, real signs by
# rational isolating intervals, reductions at the three primes above p.
from fractions import Fraction as Q
for s,p,t,b,where,d in [
    (7,13,(-1,-2,1),(-2,5,-1),[8,10],2),
    (9,17,(1,-3,0),(-5,7,1),[13,14],5)
]:
    def poly(z):
        return z**3+t[2]*z**2+t[1]*z+t[0]
    def B(z):
        return b[0]+b[1]*z+b[2]*z*z
    def times_theta(q):
        return (-q[2]*t[0],q[0]-q[2]*t[1],q[1]-q[2]*t[2])
    def norm(q):
        l,m,n=q
        r,u,v=times_theta(q)
        x,y,z=times_theta((r,u,v))
        return l*(u*z-v*y)+m*(v*x-r*z)+n*(r*y-u*x)
    roots=[z for z in range(p) if poly(z)%p==0]
    assert len(roots)==3
    assert [z for z in roots if B(z)%p==0]==where
    assert norm(b)==p*p
    assert pow(-d,(p-1)//2,p)==p-1
    assert p%s==s-1
    assert min(b[1]+2*b[2]*r for r in (-2,2))>0
    intervals=[(Q(k,10),Q(k+1,10)) for k in range(-20,20)
               if poly(Q(k,10))*poly(Q(k+1,10))<0]
    assert len(intervals)==3
    assert max(B(v) for u,v in intervals[:2])<0<B(intervals[2][0])
    print("s",s,"b",b,"norm",norm(b),"roots",roots,
          "ramified roots",where,"definite at two smaller real roots")
