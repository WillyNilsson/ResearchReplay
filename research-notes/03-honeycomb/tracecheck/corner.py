"""Exact interior six-star identity for a single macroscopic loop. Python 3 + sympy."""
from itertools import product
from collections import defaultdict
from sympy import sqrt, simplify
X=sqrt(2)
rho=sqrt(1-X/2)
rays=((1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1))
def link(b,F=None):
    # external radial edges at vertices j if and only if b[j-1] != b[j]
    nc={}
    def add(i,j):
        nc.setdefault(i,[]).append(j);nc.setdefault(j,[]).append(i)
    for j in range(6):
        if b[j]:add(10+j,20+j)
        if F==j:
            add(j,(j+1)%6)
            add(20+(j+5)%6,10+(j+1)%6)
    for j in range(6):
        if F is not None and j in [F,(F+1)%6]:continue
        L=20+(j-1)%6 if b[j-1] else j
        R=10+j if b[j] else j
        if L!=R:add(L,R)
    seen=set()
    pairs=[]
    for j in range(6):
        if j in nc and j not in seen:
            v=j;seen.add(j)
            while set(nc[v])-seen:
                v=next(iter(set(nc[v])-seen));seen.add(v)
            assert v<6
            pairs.append((j,v))
    if len(seen)!=len(nc):return None
    return tuple(pairs)
check=defaultdict(lambda:[0,0])
def term(p,i,w):
    if not p:return
    for j in range(2):check[p][j]+=w*rays[i][j]
for b in product((0,1),repeat=6):
    m=sum(int(b[j] or b[j-1]) for j in range(6))
    for j in range(6):
        L,t,R=b[j-1],b[j],b[(j+1)%6]
        D=(1+int(L==R)) if t else -X*(L+R)-L*R
        term(link(b),j,D*rho**m)
        if L and R and not t:term(link(b,j),j,X*rho**m)
assert len(check)==50
assert all(simplify(a)==0 for pair in check.values() for a in pair)
print("passed all",len(check),"nonempty star linkages")
