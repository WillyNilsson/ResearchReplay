#!/usr/bin/env python3
"""Exact rank checks for M_T, using only the Python standard library.

The three column maps are the ordinary Lie boundary, its simultaneous
augmentation by all coordinate wave maps with target boundaries added, and
the boundary on total coefficients augmented by projection to the fiber.
All ranks use rational Gaussian elimination, with sparse column dictionaries.
"""
from fractions import Fraction
from itertools import combinations
from math import comb

def sign(i):
    return -1 if i%2 else 1

def insert(j, ordered):
    return sign(sum(i<j for i in ordered)), tuple(sorted((j,)+ordered))

def cross(i,j):
    # e_i cross e_j, in the vertical positions 3,4,5.
    if i>=3 or j>=3 or i==j:
        return 0,None
    return (1 if (j-i)%3==1 else -1),6-i-j

def tuples(n,k):
    return combinations(range(n),k) if 0<=k<=n else ()

def action(i,j,T):
    # W (0..2), Z (3..5), u0 (6), remaining parameter directions (7..).
    if j<6:
        m,k=cross(i,j)
        if m:
            yield k,m
    elif j==6:
        yield i,1
    elif i<3:
        for k in range(3):
            m=T[j-7][k][i]
            if m:
                yield 3+k,m

def accumulate(col,j,a):
    c=col.get(j,0)+a
    if c:
        col[j]=c
    else:
        col.pop(j,None)

def d(c,g,T=()):
    col={}
    for i,x in enumerate(g):
        rest=g[:i]+g[i+1:]
        for j,y in enumerate(c):
            remaining=c[:j]+c[j+1:]
            for z,m in action(x,y,T):
                if z not in remaining:
                    a,t=insert(z,remaining)
                    accumulate(col,(0,t,rest),sign(i+j)*m*a)
        for j in range(i+1,len(g)):
            m,z=cross(x,g[j])
            remaining=g[:i]+g[i+1:j]+g[j+1:]
            if m and z not in remaining:
                a,t=insert(z,remaining)
                accumulate(col,(0,c,t),sign(i+j+1)*2*m*a)
    return col

def wave_aug(p,q,T):
    for c in tuples(6,p):
        for g in tuples(6,q):
            col=d(c,g)
            for i,x in enumerate(g):
                rest=g[:i]+g[i+1:]
                for r in range(len(T)+1):
                    for z,m in action(x,6+r,T):
                        if z not in c:
                            a,t=insert(z,c)
                            accumulate(col,(r+1,t,rest),sign(i)*a*m)
            yield col
    for c in tuples(6,p+1):
        for g in tuples(6,q):
            z=d(c,g)
            for r in range(len(T)+1):
                yield {(r+1,i,j):v for (_,i,j),v in z.items()}

def lifted(p,q,T):
    s=len(T)+1
    for c in tuples(6+s,p+s):
        projects=c[p:]==tuple(range(6,6+s))
        for g in tuples(6,q):
            col=d(c,g,T)
            if projects:
                col[1,c[:p],g]=1
            yield col

def rank(columns):
    pivots={}
    for col in sorted(columns,key=len):
        while col:
            row=min(col)
            if row not in pivots:
                pivots[row]={j:Fraction(a,col[row]) for j,a in col.items()}
                break
            m=-col[row]
            for j,a in pivots[row].items():
                accumulate(col,j,m*a)
    return sum(k[0]==0 for k in pivots),len(pivots)

def ordinary(p,q):
    return rank(d(c,g) for c in tuples(6,p) for g in tuples(6,q))[1]

def stats(p,q,T):
    C=comb(6,p)*comb(6,q)
    D=ordinary(p,q)
    B=ordinary(p,q+1)
    Q=ordinary(p+1,q)
    F,R=rank(wave_aug(p,q,T))
    assert F==D
    if C+(len(T)+1)*Q==R+B:
        # The projected space lies in the zero wave kernel. Skip this lift.
        return (C,D,B,Q,R,None,None),(C-D-B,0,0)
    H,S=rank(lifted(p,q,T))
    return (C,D,B,Q,R,H,S),(C-D-B,C+(len(T)+1)*Q-R-B,S-H-B)

def symmetric():
    for i in range(3):
        for j in range(i,3):
            yield tuple(tuple(int((a,b)==(i,j) or (a,b)==(j,i)) for b in range(3)) for a in range(3))


def rate_bounds(P,x,y,lo,hi):
    x,y=Fraction(x,10**6),Fraction(y,10**6)
    v={(i-3,j-3):z*x**(i-3)*y**(j-3) for (i,j),z in P.items()}
    assert min(v[k] for k in [(-2,-1),(-1,1),(1,0),(-1,0)])>8
    b1,b2=(sum(k[i]*w for k,w in v.items()) for i in [0,1])
    s=sum(v.values())
    assert Fraction(lo,1000)<s-abs(b1)-3*abs(b2)<=s<Fraction(hi,1000)
    v[(-2,-1) if b2<0 else (-1,1)]-=abs(b2)
    b=sum(i*w for (i,j),w in v.items())
    v[(-1,0) if b<0 else (1,0)]-=abs(b)
    assert min(v.values())>=0 and sum(v.values())>Fraction(lo,1000)
    assert all(sum(k[i]*w for k,w in v.items())==0 for i in [0,1])

if __name__=="__main__":
    K,A={},{}
    for p in range(7):
        for q in range(7):
            a,(h,k,r)=stats(p,q,list(symmetric()))
            assert h>=k>=r>=0
            K[p,q],A[p,q]=k,r
            print(p,q,h,k,r,flush=True)
    rate_bounds(K,695873,1493074,514223,514225)
    rate_bounds(A,584621,1801762,308772,308774)
    assert Fraction(308772,514225)>Fraction(60046,10**5)
    assert Fraction(308774,514223)<Fraction(60047,10**5)
    print("Both rate intervals and ratio bound verified.")
