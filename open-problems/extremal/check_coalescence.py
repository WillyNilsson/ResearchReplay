"""Reproducible checks for Part II of extremal.tex. Run python check_coalescence.py.

Checks the pair equations symbolically, solves the unreduced coalescing process on
small graphs over Q, and uses an independent symmetry reduction on double stars.
Floating point output illustrates the expansion. It is not part of the proof.
"""
from functools import lru_cache
from itertools import combinations, product
from math import fsum, log
from fractions import Fraction
import sympy as sp
import mpmath as mp
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.linalg import spsolve

def pair(n, db):
    N=2*n+2
    if db:
        return N*(N**2+6*N-1)/(2*(N+3))
    return N**2*(N**5+2*N**4-8*N**3+80*N**2-96*N+352)/(16*(N**3+4*N+24))

def symbolic_pair():
    n=sp.Symbol('n', positive=True)
    for db in (True,False):
        h=1/(n+1)
        a,b,g=(1,h,h) if db else (h,1,h)
        x=pair(n,db)/(2*n+2)
        y=x-1/(2*a)
        z=(1+2*n*b*y)/(2*n*b+2*g)
        u=(1+(n-1)*b/(2*a)+g*y)/(a+b+g)
        v=u+1/(2*a)
        residual=[2*a*x-1-2*a*y,
                  (a+n*b+g)*y-1-a*z-n*b*x-g*u,
                  (2*n*b+2*g)*z-1-2*n*b*y,
                  (a+n*b+g)*u-1-(n-1)*b*v-g*y,
                  2*a*v-1-2*a*u]
        assert all(sp.cancel(r)==0 for r in residual)
    print("Pair equations pass exactly in both conventions.")

def full(N, edges, db):
    deg=[sum(i==x or i==y for x,y in edges) for i in range(N)]
    q=[(x,y,sp.Rational(1,deg[x if db else y])) for u,v in edges for x,y in ((u,v),(v,u))]
    values={1<<i:sp.S.Zero for i in range(N)}
    for k in range(2,N+1):
        ids={sum(1<<j for j in c):i for i,c in enumerate(combinations(range(N),k))}
        rows={};rhs=[sp.S.One for _ in ids]
        for s,i in ids.items():
            for x,y,r in q:
                if not (s>>x & 1): continue
                t=(s^(1<<x))|(1<<y)
                rows[i,i]=rows.get((i,i),0)+r
                if t in ids:
                    j=ids[t];rows[i,j]=rows.get((i,j),0)-r
                else:
                    rhs[i]+=r*values[t]
        A=sp.SparseMatrix(len(ids),len(ids),rows)
        sol=sp.linsolve((A,sp.Matrix(rhs)))
        v=next(iter(sol))
        values.update({s:v[i] for s,i in ids.items()})
    return {s:t*N for s,t in values.items()}

def star(n):
    return [(0,1)]+[(0,i+2) for i in range(n)]+[(1,i+n+2) for i in range(n)]

def barbell(n):
    return (list(combinations(range(n),2))+list(combinations(range(2*n,3*n),2))+
            [(x,x+1) for x in range(n-1,2*n)])

def raw_checks():
    for n in (1,2,3):
        N=2*n+2
        for db in (True,False):
            v=full(N,star(n),db)
            assert v[(1<<2)|(1<<(n+2))]==pair(sp.Integer(n),db)
            ans=v[(1<<N)-1]
            print("Unreduced double star",n,"db" if db else "bd",ans)
            assert abs(float(ans)-reduced(n,db))<1e-8
    for n,exact in ((2,sp.Rational(102156,1243)),(3,207.215)):
        ans=full(3*n,barbell(n),False)[(1<<(3*n))-1]
        print("Unreduced barbell",n,"bd",ans,float(ans))
        if n==2: assert ans==exact
        else: assert abs(float(ans)-exact)<.001

def reduced(n,db):
    a,b,g=(1,1/(n+1),1/(n+1)) if db else (1/(n+1),1,1/(n+1))
    v={}
    for k in range(1,2*n+3):
        states=[]
        for h,H in product((0,1),repeat=2):
            for l in range(max(0,k-n-h-H),min(n,k-h-H)+1):
                states.append((l,h,k-h-H-l,H))
        if k==1:
            v={s:0 for s in states};continue
        pos={s:i for i,s in enumerate(states)}
        ix=[];jx=[];coef=[];rhs=np.ones(len(states))
        def add(i,j,r):
            ix.append(i);jx.append(j);coef.append(r)
        for i,s in enumerate(states):
            for flip in (False,True):
                l,h,L,H=(s[2:]+s[:2]) if flip else s
                def move(t,r):
                    if r==0:return
                    if flip:t=t[2:]+t[:2]
                    add(i,i,r)
                    if t in pos:add(i,pos[t],-r)
                    else:rhs[i]+=r*v[t]
                move((l-1,1,L,H),a*l)
                if h:
                    move((l,0,L,H),b*l)
                    move((l+1,0,L,H),b*(n-l))
                    move((l,0,L,1),g)
        A=coo_matrix((coef,(ix,jx)),shape=(len(states),len(states))).tocsc()
        y=spsolve(A,rhs)
        v={s:y[j] for s,j in pos.items()}
    return (2*n+2)*v[n,1,n,1]

def print_checks():
    mp.mp.dps=35
    c=mp.mpf('.25')-8/mp.pi**3*mp.fsum((-1)**j/((2*j+1)**3*mp.cosh((2*j+1)*mp.pi/2)) for j in range(60))
    print("c_1 =",c)
    print("2 c_1 / 9 =",2*c/9)
    print("Double star. Test (Tdb-N^2/2-N log N)/N and (Tbd-N^4/16)/N^3.")
    print("Expected limits",float(1.5+mp.euler-mp.log(2)),.375)
    for n in (10,30,60,100,180,300):
        N=2*n+2
        x=reduced(n,True); y=reduced(n,False)
        print(f"N={N:4}  {(x-N*N/2-N*log(N))/N:.8f}  {(y-N**4/16)/N**3:.8f}")
if __name__=="__main__":
    symbolic_pair()
    raw_checks()
    print_checks()
