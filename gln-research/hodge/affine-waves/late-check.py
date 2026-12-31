#!/usr/bin/env python3
"""Check all first-row ranks for small m by direct generator exterior maps over Q."""
from itertools import combinations
from fractions import Fraction
import math

def add(v,k,c):
    a=v.get(k,0)+c
    if a:v[k]=a
    else:v.pop(k,None)

def insert(piv,v):
    while v:
        i=min(v)
        if i not in piv:
            piv[i]={j:Fraction(c,v[i]) for j,c in v.items()}
            return
        a=-v[i]
        for j,c in piv[i].items():add(v,j,a*c)

def shifts(m,l):
    # N columns f_i and h_i, then u0 and u1,...,um; g_0..g_{m-1}, k_0..k_{m-1}.
    T={2*m:l}
    if l<m:
        T[2*m+1+l]=m+l
        if l+1<m:T[l]=m+l+1
    return T

def expand(b,T):
    v={():1}
    for i in b:
        n={}
        for w,a in v.items():
            for j in ([i,T[i]] if i in T else [i]):
                if j not in w:add(n,tuple(sorted(w+(j,))),a*(-1)**sum(t>j for t in w))
        v=n
    add(v,b,-1)
    return v

def test(m):
    basis=list(combinations(range(3*m+1),m+2))
    E=[{} for _ in range(m+1)]
    for l in range(2*m):
        T=shifts(m,l)
        for b in basis:
            if all(j not in T for j in b) and b[1]!=2*m: continue
            v=expand(b,T)
            entries=[(sum(x<2*m for x in I)-1,(0,I),a) for I,a in v.items()]
            if b[1]==2*m:entries.append((0,(1,l,b[0]),1))
            for r in range(1,m+2):
                out={k:a for degree,k,a in entries if degree<r}
                if out:insert(E[r-1],out)
    boundaries=(m-1)*(2*m-1)
    observed=[sum(row[0] for row in piv)-boundaries for piv in E]
    predicted=[2*m*m+2*m]+[m*m+m+int(m>=r)+math.comb(max(0,m-2*r+2),2) for r in range(2,m+2)]
    print("m =",m,"observed",observed,"predicted",predicted,flush=True)
    assert observed==predicted

if __name__=="__main__":
    for m in range(2,6):test(m)
