"""Exact coefficient checks for the coherent boundary. Uses only Python integers."""
from collections import defaultdict
from itertools import product

class P(dict):
    # Z[e, X^{+-1}, Y^{+-1}, W]/(W^16+1), W=exp(pi*i/16)
    def __add__(f,g):
        t=P(f)
        for a,b in g.items():
            t[a]=t.get(a,0)+b
            if not t[a]: del t[a]
        return t
    def __neg__(f):
        return P({a:-b for a,b in f.items()})
    def __sub__(f,g):
        return f+-g
    def __mul__(f,g):
        t=defaultdict(int)
        for (j,a,b,c),p in f.items():
            for (k,d,h,m),q in g.items():
                z,r=divmod(c+m,16)
                t[j+k,a+d,b+h,r]+=(-1 if z else 1)*p*q
        return P({a:b for a,b in t.items() if b})

def exp(a,b,c):
    z,r=divmod(c,16)
    return P({(0,a,b,r):-1 if z%2 else 1})

def sine(a):
    x,y,z=a
    return exp(x,y,z)-exp(-x,-y,-z)

def shift(A,c):
    x,y,z=A
    return (x,y,z+c)

def neg(A):
    return tuple(-a for a in A)

def plus(A,B):
    return tuple(a+b for a,b in zip(A,B))

e=P({(1,0,0,0):1})
q=exp(0,0,4)
qi=exp(0,0,-4)
l=sine((0,0,2))
d=sine((0,0,4))

def R(A):
    v=sine(A);u=sine(shift(neg(A),6))
    c=u*sine(shift(neg(A),4));b=v*sine(shift(A,-2))
    t=sine(shift(A,4))*sine(shift(A,6))
    return {(0,0):c,(8,8):c,
            (1,1):v*u,(3,3):v*u,(5,5):v*u,(7,7):v*u,
            (1,3):d*u,(3,1):d*u,(5,7):d*u,(7,5):d*u,
            (2,2):b,(6,6):b,(4,4):t,
            (2,4):d*v*qi,(4,2):d*v*q,
            (4,6):d*v*qi,(6,4):d*v*q,
            (2,6):c+b*qi*qi,(6,2):c+b*q*q},t

def capdata(A):
    k=sine(shift(neg(A),3))*l
    h=sine(shift(A,3))*l
    f=sine(plus(A,A))*e
    return k,h,f*l,f*e*sine(shift(A,-1))

def D(A):
    k,h,f,m=capdata(A)
    return {(0,0):k,(1,1):h,(2,2):k,(0,1):f,(1,2):f*q,(0,2):m*q}

def cap(A):
    k,h,f,m=capdata(A)
    return {(0,2):k*q,(1,1):h,(2,0):k*qi,(0,1):f,(1,0):f,(0,0):m},h

def out(A):
    k,h,f,m=capdata(A)
    return {(0,0):k,(1,1):h,(2,2):k,(1,0):f,(2,1):f*qi,(2,0):m*qi}

def mul(F,G):
    u=defaultdict(P)
    for (a,b),f in F.items():
        for (c,d),g in G.items():
            if b==c: u[a,d]=u[a,d]+f*g
    return {i:p for i,p in u.items() if p}

def tensor(F,G):
    return {(3*a+c,3*b+d):f*g for (a,b),f in F.items() for (c,d),g in G.items()}

def T(F):
    return {(b,a):f for (a,b),f in F.items()}

def vector(F):
    return {(3*a+b,0):f for (a,b),f in F.items()}

def scale(F,x):
    return {a:f*x for a,f in F.items() if f*x}

def oper(F,p,r):
    return {(a%3,b%3):f for (a,b),f in F.items() if a//3==p and b//3==r}

def coherent(F,r):
    A=oper(F,1,r)
    for ij,v in oper(F,0,r).items(): A[ij]=A.get(ij,P())+e*v
    return A

def check(name,F,G):
    if F!=G:
        for i in sorted(set(F)|set(G)):
            a=F.get(i,P())-G.get(i,P())
            if a: raise ArithmeticError((name,i,a))
    print(name,'passed')

def verify():
    I={(a,a):exp(0,0,0) for a in range(3)}
    X,Y=(1,0,0),(0,1,0)
    Z=shift(neg(X),6)
    F=tensor(D(X),I)
    G=tensor(I,D(Y))
    U,_=R(plus(X,neg(Y)))
    V,_=R(plus(X,Y))
    check('reflection',mul(mul(U,F),mul(T(V),G)),mul(mul(G,V),mul(F,T(U))))
    U,p=R(plus(X,neg(Z)))
    C,s=cap(X)
    E,t=cap(Z)
    check('crossing',scale(mul(U,vector(C)),t),scale(vector(T(E)),s*p))
    U,p=R(X)
    V,s=R(Z)
    H=out(shift(neg(X),3))
    for j in range(3):
        check('output '+str(j),scale(mul(H,coherent(U,j)),s),
              scale(mul(coherent(V,j),H),p))
    # Direct four-auxiliary cap exchange, no relabeling of tensor slots.
    def act(F,a,b,x,trans=False):
        R0,r=R(x); A=T(R0) if trans else R0
        W=defaultdict(P)
        for v,f in F.items():
            for (m,j),p in A.items():
                if j==3*v[a]+v[b]:
                    y=list(v); y[a],y[b]=divmod(m,3); z=tuple(y)
                    W[z]=W[z]+f*p
        return {k:g for k,g in W.items() if g}
    v={a+b:p*f for a,p in cap(X)[0].items() for b,f in cap(Y)[0].items()}
    d=plus(X,neg(Y))
    u=plus(Z,neg(Y))
    check('cap exchange',act(act(v,1,2,u),0,2,d),act(act(v,0,3,u,True),1,3,d,True))

if __name__=='__main__':verify()
