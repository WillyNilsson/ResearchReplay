"""Finite checks for binary.tex. The order and lifting claims over fields are written proofs."""
from fractions import Fraction as Q
from itertools import product,combinations
from math import isqrt, factorial


def require(x):
    if not x:
        raise AssertionError("finite test failed")


def invertible(rows):
    basis={}
    for x in rows:
        while x and x.bit_length() in basis:
            x ^= basis[x.bit_length()]
        if not x:
            return False
        basis[x.bit_length()]=x
    return True


def prob(m,h):
    n=m+h
    edges=list(combinations(range(n),2))
    hits=[0,0]
    for bits in range(1<<len(edges)):
        A=[0]*n
        for k,(i,j) in enumerate(edges):
            if bits>>k&1:
                A[i]|=1<<j
                A[j]|=1<<i
        if not invertible([x&((1<<m)-1) for x in A[:m]]):
            continue
        for eps in range(1<<m):
            nb=0
            for s in range(1<<h):
                diag=eps+(s<<m)
                nb+=invertible([x^(diag&(1<<i)) for i,x in enumerate(A)])
            # Conditional on A,eps the two diagonal shifts s and s+eta
            # are independent uniform words. The off-diagonal entries agree.
            hits[0]+=nb
            hits[1]+=nb*nb
    return (Q(hits[0],1<<(len(edges)+n)),Q(hits[1],1<<(len(edges)+n+h)))


def probabilities():
    P={}
    for m,h in [(0,0),(0,1),(0,2),(0,3),(0,4),(2,0),(2,1),(2,2),(2,3),(4,0),(4,1)]:
        P[m,h]=prob(m,h)
        print("m h and probabilities for a=2 and a>=3:",m,h,*P[m,h])
    require(P[2,0]==(Q(3,8),Q(3,8)))
    require(P[0,1]==(Q(1,2),Q(1,4)))
    # Counting B=C4 or C2, degree four. In degree eight test B=C4.
    def ratio(a,m,k):
        return Q(1,(2**m)*factorial(m))*sum(
            P[m,h][int(a>2)]/((2**h)*(12**(k-h))*factorial(h)*factorial(k-h))
            for h in range(k+1))
    require(ratio(2,2,0)==Q(3,64))
    require(ratio(2,0,1)==Q(1,3))
    require(ratio(3,0,1)==Q(5,24))
    require(Q(1,64)/ratio(2,2,0)==Q(1,3))
    require(Q(1,12)/ratio(2,0,1)==Q(1,4))
    # A nonsingular alternating A0 does not imply B1 nonsingular.
    require(invertible([2,1]) and not invertible([3,3]))
    # First two tests can pass when B2 is singular.
    require(invertible([]) and invertible([1]) and not invertible([0]))


def group_ring():
    # Coefficients in a direct sum of two copies of F_2[t]/t^k,
    # packed two bits at a time, t=tau-1. Thus tau*x=x XOR (x<<2).
    def act(x,j,k):
        for i in range(j):
            x=(x^(x<<2))&((1<<(2*k))-1)
        return x
    def rho(x):
        require(x%4==0)
        return (x>>2)&15
    for x in range(256):
        require(act(x,4,4)==x)
        require(act(x,2,4)^x==(x%16)<<4)
        for i in range(4):
            require(act(x,i,4)%16==act(x%16,i,2))
            if x%4==0:
                require(rho(act(x,i,4))==act(rho(x),i,2))
    for u in range(16):
        require(rho(u<<4)==(u%4)<<2)
        for v in range(0,256,4):
            require(rho(v^(u<<4))==rho(v)^((u%4)<<2))
    # Local coboundary when R/F has residue degree two and inertia two.
    for m in range(4):
        local=[act(m,i,4)^m for i in range(4)]
        require(all(c%16==((i%2)*m)<<2 for i,c in enumerate(local)))
        require(rho(local[2])==m<<2)
        for i,j in product(range(4),repeat=2):
            require(local[(i+j)%4]==local[i]^act(local[j],i,4))
    # Projection and transfer are adjoints in the basis of powers of tau.
    def cosets(x,k):
        y=0
        for i in range(k):
            y ^= act((x>>(2*i))%4,i,k)
        return y
    def pairing(x,y,k):
        a,b=cosets(x,k),cosets(y,k)
        return sum(((a>>(2*i))&1)*((b>>(2*i+1))&1)
                   +((a>>(2*i+1))&1)*((b>>(2*i))&1) for i in range(k))%2
    for u,v in product(range(256),range(16)):
        require(pairing(u,v<<4,4)==pairing(u%16,v,2))
    for u,v in product(range(16),range(4)):
        require(pairing(u,v<<2,2)==pairing(u%4,v,1))
    print("Transfer, projection and division by t: all 256 module elements")


def frobenius():
    def mul(g,x,n):
        a,b,c,d=g
        u,v=x
        return (a*u+b*v)%n,(c*u+d*v)%n
    M=list(product(range(2),repeat=2))
    E4=list(product(range(4),repeat=2))
    counts={}
    for g in product(range(4),repeat=4):
        a,b,c,d=g
        det=(a*d-b*c)%4
        if det%2==0:
            continue
        line=[v for v in M if mul(g,v,2)==v]
        if len(line)==1:
            continue
        for x in E4:
            y=x
            for j in range(4):
                y=mul(g,y,4)
            require(y==x)
        if len(line)==4:
            require(all(mul(g,mul(g,x,4),4)==x for x in E4))
            continue
        m=line[1]
        delta=int((1-a-d+det)%4!=0)
        counts[det,delta]=counts.get((det,delta),0)+1
        for x in E4:
            if tuple(i%2 for i in x)!=m:
                continue
            y=mul(g,x,4)
            w=tuple(((u-v)%4)//2 for u,v in zip(y,x))
            require(int(w not in line)==delta)
            jword=tuple(u^v for u,v in zip(mul(g,w,2),w))
            z=mul(g,y,4)
            require(jword==tuple(((u-v)%4)//2 for u,v in zip(z,x)))
            require(jword==tuple(delta*i for i in m))
    require(all(counts[j,k]==12 for j in (1,3) for k in (0,1)))
    print("Transposition lifts by determinant and order bit:",sorted(counts.items()))


def blocks():
    # Equality of T^2 ranks on ker(T^3) and ker(T^4) rules out length >=4.
    for ell in range(1,1025):
        h3=max(0,min(3,ell)-2)
        h4=max(0,min(4,ell)-2)
        require((h3==h4)==(ell<=3))
    # The rank inequalities force no future split place and equal kernels.
    checked=0
    for z,b,k12,k2 in product(range(14),repeat=4):
        if k12>=z and k2>=k12-b and k2+2*b<=z:
            require(b==0 and k2==k12==z)
            checked+=1
    print("Length and strict local kernel checks:",1024,checked)


def examples():
    # Norms in the cubic ring x^3=4x-10 by a multiplication matrix.
    def norm(a,b,c):
        rows=((a,b,c),(-10*c,a+4*c,b),(-10*b,4*b-10*c,a+4*c))
        x,y,z=rows
        return sum(x[i]*(y[(i+1)%3]*z[(i+2)%3]-z[(i+1)%3]*y[(i+2)%3]) for i in range(3))
    def isprime(q):
        return q>=2 and all(q%i for i in range(2,isqrt(q)+1))
    def roots(q):
        return [r for r in range(q) if (r**3-4*r+10)%q==0]
    def order(q):
        y=[0]*q
        for i in range(q):
            y[(i*i+i)%q]+=1
        return 1+sum(y[(i**3-i+1)%q] for i in range(q))
    for q,r,u,v,edge,expected,passes in [
        (89,1753,56,391,1230,(96,1768),True),
        (29,1621,128,175,1123,(26,1684),True),
        (29,2341,200,167,661,(26,2378),False)]:
        D=q*r
        require(isprime(q) and isprime(r) and q!=r)
        require(D==u*u+v*v and D%8==1 and u%8==0)
        for p in (13,47):
            require(sum(1 for i in range(p) if (i**4-2*D*i*i+D*v*v)%p==0)==4)
        require(len(roots(q))==1 and roots(r)==[edge])
        t=roots(q)[0]
        a,b,c=(-143,-38,5) if q==29 else (4049,-1620,-1118)
        require(norm(a,b,c)==q*q and b%2==0 and c%q!=0)
        require((b-c*t)%q==0 and (a-c*(t*t-4))%q==0)
        require(pow(a+b*edge+c*edge**2,(r-1)//2,r)==r-1)
        require((order(q),order(r))==expected)
        e,f=[k%4//2 for k in expected]
        require(invertible([2+e,1+2*f])==passes)
        print("Conductor, two order bits, pass:",D,e,f,passes)


if __name__=="__main__":
    examples()
    probabilities()
    group_ring()
    frobenius()
    blocks()
