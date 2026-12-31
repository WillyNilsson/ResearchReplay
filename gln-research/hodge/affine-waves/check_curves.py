#!/usr/bin/env python3
"""Raw generator exterior matrices against trace and Jacobian tests, over Q."""
from itertools import combinations
from fractions import Fraction as Q
import random

def plus(a,b): return tuple(x+y for x,y in zip(a,b))
def neg(a): return tuple(-x for x in a)
def col(A,i): return tuple(row[i] for row in A)
def transpose(A): return tuple(zip(*A))
def add(A,B): return tuple(map(plus,A,B))
def dot(v,w):return sum(x*y for x,y in zip(v,w))
def mv(A,v):return tuple(dot(row,v) for row in A)
def cross(u,v):return tuple(u[(i+1)%3]*v[(i+2)%3]-u[(i+2)%3]*v[(i+1)%3] for i in range(3))
def tracepair(A,J):return sum(dot(row,col(J,i)) for i,row in enumerate(A))
basis=tuple(tuple(int(i==j) for j in range(3)) for i in range(3))
def sparse_acc(v,i,x):
    val=v.get(i,0)+x
    if val:v[i]=val
    else:v.pop(i,None)
class Elimination:
    def __init__(self):self.piv={}
    def add(self,v):
        v=dict(v)
        while v:
            i=min(v)
            a=v[i]
            w=self.piv.get(i)
            if w is None:
                self.piv[i]={j:Q(x,a) for j,x in v.items()}
                return
            for j,x in w.items():sparse_acc(v,j,-a*x)
def wedge_column(b,columns):
    val={():1}
    for i in b:
        nxt={}
        for I,x in val.items():
            for j,y in columns[i].items():
                if j in I:continue
                sign=(-1)**sum(t>j for t in I)
                sparse_acc(nxt,tuple(sorted(I+(j,))),sign*x*y)
        val=nxt
    return val
def generator_columns(k,T):
    # E=u0,W,Z,U'. Acting on vectors, generator k < 3 is g_k, otherwise central.
    n=7+len(T)
    A=[{i:1} for i in range(n)]
    if k>=3:
        A[0][4+k-3]=1
    else:
        A[0][1+k]=1
        for i in range(3):
            for j,x in enumerate(cross(basis[k],basis[i])):
                if x:A[1+i][4+j]=x
        for a,t in enumerate(T):
            for j,x in enumerate(col(t,k)):
                if x:A[7+a][4+j]=x
    return A
def projected_kernel(T):
    r=len(T); n=7+r
    C=list(combinations(range(n),r+2))
    nbr={b:i for i,b in enumerate(C)}
    M=len(C)
    e=Elimination()
    for k in range(6):
        A=generator_columns(k,T)
        for b in C:
            v={nbr[I]:x for I,x in wedge_column(b,A).items()}
            sparse_acc(v,nbr[b],-1)
            if b[0]==0 and 1<=b[1]<=6 and b[2:]==tuple(range(7,7+r)):
                v[M+6*k+b[1]-1]=1
            e.add(v)
    # Pivots below the boundary rows span all images of lifted ordinary cycles.
    return [[w.get(M+j,Q(0)) for j in range(36)] for i,w in e.piv.items() if i>=M]

def triple(A,B,C,J):
    def pair(U,V):
        z=(0,0,0)
        for j in range(3):z=plus(z,cross(mv(U,col(J,j)),col(V,j)))
        return z
    return plus(mv(A,pair(B,C)),plus(mv(B,pair(C,A)),mv(C,pair(A,B))))
def test(J,T):
    out=[tracepair(A,J) for A in T]
    for A,B,C in combinations(T,3): out.extend(triple(A,B,C,J))
    return out
def symbasis():
    for i in range(3):
        for j in range(i,3):
            yield tuple(tuple(int((a,b)==(i,j) or (a,b)==(j,i)) for b in range(3)) for a in range(3))
def saturation(T,d):
    """Dimension in degree two after colon by m^d, using Macaulay matrices."""
    from itertools import combinations_with_replacement as cwr
    def mon(k):
        return list(cwr(range(3),k))
    ind={m:i for i,m in enumerate(mon(d+2))}
    width=len(ind)
    e=Elimination()
    for a,m in enumerate(mon(d)):
        for t in T:
            for n in mon(d):
                v={}
                for i in range(3):
                    for j in range(3):
                        sparse_acc(v,a*width+ind[tuple(sorted(n+(i,j)))],t[i][j])
                e.add(v)
    initial=len(e.piv)
    for x in mon(2):
        e.add({a*width+ind[tuple(sorted(m+x))]:1 for a,m in enumerate(mon(d))})
    return len(e.piv)-initial

def more():
    """Independent sample checks of the slope cocycles and presentation matrix."""
    rng=random.Random(30122026)
    vec=lambda:tuple(rng.randint(-8,8) for _ in range(3))
    mat=lambda:tuple(vec() for _ in range(3))
    def tr(M):return sum(M[i][i] for i in range(3))
    for _ in range(300):
        u,v,w,b,x,y=[vec() for i in range(6)]
        M,T=mat(),mat()
        T=add(T,transpose(T))
        r=plus(u,w); s=plus(plus(v,b),cross(u,w))
        xx=plus(x,w); yy=plus(plus(plus(y,cross(w,x)),b),mv(T,w))
        eta=tuple(M[(i+2)%3][(i+1)%3]-M[(i+1)%3][(i+2)%3] for i in range(3))
        def m(a,b,x,y):
            return 2*dot(mv(M,a),x)+dot(mv(M,a),a)+dot(eta,b)
        def n(a,b,x,y):
            return 2*(dot(b,x)+dot(a,y)+dot(a,b))+dot(a,mv(T,a))
        for f in [m,n]:
            assert f(r,s,x,y)==f(u,v,xx,yy)+f(w,b,x,y)
        for i in range(3):
            j,k=(i+1)%3,(i+2)%3
            got=plus(cross(basis[j],col(M,k)),neg(cross(basis[k],col(M,j))))
            assert got==plus(tuple(tr(M)*z for z in basis[i]),neg(M[i]))
    print("300 exact affine cocycle and relation checks passed.")


def check(name,T,want=None):
    W=projected_kernel(T)
    for v in W:
        J=tuple(tuple(v[6*i:6*i+3]) for i in range(3))
        assert transpose(J)==J,(name,J)
        assert not any(test(J,T)),(name,J,test(J,T))
    e=Elimination()
    for J in symbasis():e.add({i:x for i,x in enumerate(test(J,T)) if x})
    rank=6-len(e.piv)
    assert len(W)==27+rank,(name,rank,len(W))
    assert saturation(T,2)==rank==saturation(T,3),name
    if want is not None:assert rank==want,(rank,want)
    print(f"{name:20s} r={len(T)}  projected dimension={len(W)}  J dimension={rank}",flush=True)
def main():
    assert __debug__, 'run without -O'
    more()
    u,v,w,y,z,h=list(symbasis())
    A=add(u,tuple(map(neg,y)));B=add(y,tuple(map(neg,h)))
    C=v
    assert triple(A,B,C,basis)==(0,0,2)
    check("rational",[],6)
    check("scalar",[basis],5)
    check("pair",[A,B],4)
    check("ternary triple",[A,B,C])
    check("diagonal",[u,y,h],0)
    check("linear factor",[u,v,w],3)
    check("fat point",[u,v,y],3)
    check("length two",[u,y,w],2)
    check("full symmetric",list(symbasis()),0)
    rand=random.Random(310126)
    for r in range(1,5):
        for k in range(2):
            T=[]
            for _ in range(r):
                M=tuple(tuple(rand.randint(-2,2) for _ in range(3)) for _ in range(3))
                T.append(M if k==0 else add(M,transpose(M)))
            check(f"random-{r}-{k}",T)
if __name__=="__main__":main()
