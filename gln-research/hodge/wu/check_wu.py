"""Finite consistency tests in Chern-class subrings of Grassmannians Gr(2,N).
All data use formal Chow roots of the dual rank-two tautological bundle.
No claim of testing nonalgebraic de Rham classes or the comparison theorem.
"""
from functools import lru_cache

one = {(0,0): 1}
zero = {}
x,y = {(1,0):1}, {(0,1):1}

def add(a,b,mul=1):
    out=a.copy()
    for ij,v in b.items():
        out[ij]=(out.get(ij,0)+mul*v)%p
        if not out[ij]: del out[ij]
    return out

def prod(*args):
    out=one
    for b in args:
        t={}
        for (i,j),u in out.items():
            for (k,l),v in b.items():
                if i+k >= N or j+l >= N or i+j+k+l>d: continue
                ij=(i+k,j+l)
                t[ij]=(t.get(ij,0)+u*v)%p
        out={ij:v for ij,v in t.items() if v}
    return out

def power(a,n):
    t=one
    while n:
        if n&1: t=prod(t,a)
        n>>=1
        if n: a=prod(a,a)
    return t

def inv(a):
    t=one
    while True:
        t1=add(t,prod(t,add(one,prod(a,t),-1)))
        if t==t1: return t
        t=t1

def L(a):
    t=zero
    while a:
        t=add(t,a)
        a=add(zero,power(a,p),-1)
    return t

def integral(a):
    return (a.get((N-2,N-2),0)-a.get((N-1,N-3),0))%p

@lru_cache(None)
def symmetric(i,j,sub):
    a,b=(l1,l2) if sub else (x,y)
    t=prod(power(a,i),power(b,j))
    return t if i==j else add(t,{(l,k):v for (k,l),v in t.items()})

def basis(deg):
    for j in range(max(0,deg-(N-2)),deg//2+1):
        yield deg-j,j

def test(N0,p0):
    global N,p,d,l1,l2
    symmetric.cache_clear()
    p=p0
    N=N0
    d=2*(N-2)
    l1,l2=L(x),L(y)
    def w(a): return add(one,power(a,p-1))
    wu=prod(power(w(l1),N),power(w(l2),N),inv(power(w(add(l1,l2,-1)),2)))
    total=nonzero=0
    for r in range(d//p+1):
        for i,j in basis(r):
            u=symmetric(i,j,False)
            for k,l in basis(d-p*r):
                s=symmetric(k,l,False)
                lhs=integral(prod(power(u,p),s))
                rhs=integral(prod(u,wu,symmetric(k,l,True)))
                assert lhs==rhs,(N,p,i,j,k,l,lhs,rhs)
                total+=1
                nonzero+=int(bool(lhs))
    return total,nonzero

if __name__=="__main__":
    for q in (2,3,5,7,11,13):
        rows=[test(n,q) for n in range(3,23)]
        print(q,*(sum(v) for v in zip(*rows)),flush=True)
