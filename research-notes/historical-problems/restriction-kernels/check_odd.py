"""Finite algebra tests for odd.tex. No cohomological existence claims.

The first test uses genuinely nontrivial actions both on M and on mu_p.
The second computes a lifting obstruction across all special-linear
lifts modulo 9. The last tests check the nilpotent norm calculation.
"""
from itertools import product
from math import comb, gcd


def require(test, *witness):
    if not test:
        raise AssertionError(witness)


def determinant(a):
    x,y,z,t = a
    return x*t-y*z


def det(u,v):
    return u[0]*v[1]-u[1]*v[0]


def mul(a,b,n):
    x,y,z,t = a
    r,s,u,v = b
    return ((x*r+y*u)%n,(x*s+y*v)%n,(z*r+t*u)%n,(z*s+t*v)%n)


def act(a,u,n):
    x,y,z,t = a
    return ((x*u[0]+y*u[1])%n,(z*u[0]+t*u[1])%n)


def cochains(p):
    def plus(u,v):
        return ((u[0]+v[0])%p,(u[1]+v[1])%p)
    def times(s,u):
        return (s*u[0]%p,s*u[1]%p)
    # Elements are (matrix, z, C, chi, v).  u=chi*z-v.
    def compose(g,h):
        a,x,c,s,v = g
        b,y,d,t,w = h
        ay = act(a,y,p)
        return (mul(a,b,p),plus(x,ay),(c+determinant(a)*d-det(x,ay))%p,
                (s+t)%p,plus(plus(v,act(a,w,p)),times(s,ay)))
    def u(g):
        return plus(times(g[3],g[1]),times(-1,g[4]))
    def coc(g,h,sign=-1):
        a,x,c,s,v = g
        return (det(v,act(a,h[1],p))+sign*s*determinant(a)*h[2])%p
    def dc(g,h,k,sign=-1):
        return (determinant(g[0])*coc(h,k,sign)-coc(compose(g,h),k,sign)
                +coc(g,compose(h,k),sign)-coc(g,h,sign))%p
    e1,e2,O = (1,0),(0,1),(0,0)
    samples=[]
    for a in ((1,0,0,1),(1,1,0,1),(0,1,p-1,0),(p-1,0,0,1),(2,0,0,1)):
        require(determinant(a)%p)
        for x,c,s,v in [(e1,1,0,e2),(e2,0,1,O),(O,2,1,e1),((1,1),2,2,(2,1))]:
            samples.append((a,x,c,s,v))
    for g,h in product(samples,repeat=2):
        require(u(compose(g,h))==plus(plus(u(g),act(g[0],u(h),p)),
                                       times(h[3],g[1])),p,g,h)
    fail_sign=0
    for g,h,k in product(samples,repeat=3):
        require(compose(compose(g,h),k)==compose(g,compose(h,k)),p,g,h,k)
        require(dc(g,h,k)==0,p,g,h,k)
        fail_sign += int(dc(g,h,k,1)!=0)
    require(fail_sign>0)
    # Values of the group commutator on the translation kernel.
    vals = set()
    for x1,x2,y1,y2 in product(range(p),repeat=4):
        x,y=(x1,x2),(y1,y2)
        a,b=((1,0,0,1),x,0,0,O),((1,0,0,1),y,0,0,O)
        c=(compose(a,b)[2]-compose(b,a)[2])%p
        require(c==(-2*det(x,y))%p)
        vals.add(c)
    require(len(vals)==p)
    # At the unipotent prime the corrected cochain has zero defect
    # and the unramified reading pairs perfectly against inertia.
    inv2=pow(2,-1,p)
    for s,t in product(range(p),repeat=2):
        require((inv2*(s*s+t*t-(s+t)**2)+s*t)%p==0)
    require({det((0,b),e1)%p for b in range(p)}==set(range(p)))
    print("Prime, two-cocycle triples, failures with wrong sign, central values:",
          p,len(samples)**3,fail_sign,len(vals))


def lifting():
    counts = [0]*3
    for a,b,c,d in product(range(3),repeat=4):
        g=(1+3*a,1+3*b,3*c,1+3*d)
        if determinant(g)%9 != 1:
            continue
        readings=set()
        for u,v in product(range(3),repeat=2):
            mb=(1+3*u,3*v)
            fm=act(g,mb,9)
            diff=tuple((x-y)%9 for x,y in zip(fm,mb))
            require(all(x%3==0 for x in diff))
            # The quotient M/(F-1)M is the second coordinate.
            readings.add(diff[1]//3)
        require(readings=={c})
        counts[c]+=1
        require(len(set(range(3))-{0,c})>=1)
    require(counts==[9,9,9])
    print("Special-linear lifts modulo nine by forbidden reading:",counts)


def shapes():
    cases=0
    for p,a in [(3,1),(3,2),(3,3),(5,2),(7,2)]:
        for c in range(1,a+1):
            g=(1,1,p**c,1+p**c)
            require(determinant(g)==1)
            for j in range(1,a+1):
                n=p**j
                fixed=[v for v in product(range(n),repeat=2) if act(g,v,n)==v]
                require(len(fixed)==p**min(c,j) and all(v[1]==0 for v in fixed))
                cases+=1
    print("Unipotent local kernel tests through every smaller layer:",cases)
    for p in (5,7,11,13,17,19,23,29,31):
        # Coefficients of sum_{i < p} (1+N)^i modulo N^4.
        coeffs=[sum(comb(i,j) for i in range(p)) for j in range(4)]
        require(coeffs==[comb(p,j+1) for j in range(4)])
        require(coeffs[0]==p and all(c%p==0 for c in coeffs))
        require(gcd(coeffs[0]//p,p)==1)
    require([sum(comb(i,j) for i in range(3)) for j in range(4)]==[3,3,1,0])
    print("First-layer norm polynomials at odd primes through 31: passed")


if __name__=="__main__":
    for p in [3,5,7]:
        cochains(p)
    lifting()
    shapes()
