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

def wave_aug(p,T):
    for c in tuples(6,p):
        for g in tuples(6,p):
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
        for g in tuples(6,p):
            z=d(c,g)
            for r in range(len(T)+1):
                yield {(r+1,i,j):v for (_,i,j),v in z.items()}

def lifted(p,T):
    s=len(T)+1
    for c in tuples(6+s,p+s):
        projects=c[p:]==tuple(range(6,6+s))
        for g in tuples(6,p):
            col=d(c,g,T)
            if projects:
                col[1,c[:p],g]=1
            yield col

def rank(columns):
    pivots={}
    for col in columns:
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

def stats(p,T):
    C=comb(6,p)**2
    D=ordinary(p,p)
    B=ordinary(p,p+1)
    Q=ordinary(p+1,p)
    F,R=rank(wave_aug(p,T))
    assert F==D
    H,S=rank(lifted(p,T))
    return (C,D,B,Q,R,H,S),(C-D-B,C+(len(T)+1)*Q-R-B,S-H-B)

def symmetric():
    for i in range(3):
        for j in range(i,3):
            yield tuple(tuple(int((a,b)==(i,j) or (a,b)==(j,i)) for b in range(3)) for a in range(3))

if __name__=="__main__":
    u,v,w,y,z,h=list(symmetric())
    I=((1,0,0),(0,1,0),(0,0,1))
    for name,T in (("rational",[]),("scalar",[I]),("diagonal",[u,y,h]),("full",list(symmetric()))):
        print(name,"p  C D B Q R H S | cohomology kernel lifted")
        for p in range(7):
            a,b=stats(p,T)
            print(p,*a,"|",*b,flush=True)
