"""Exact branch-point and adjunction computations for rank321.tex."""
from fractions import Fraction
from itertools import product, permutations
from collections import deque
from bisect import bisect_right
from math import gcd

EXPONENTS={
  7: [((2,5,5,5,11),(-1,1,1,1,-2)), ((2,3,3,6),(-1,2,2,-3)),
      ((8,8,12),(-4,3,1)), ((4,12,12),(-2,1,1))],
  9: [((2,4,4,4,4),(-1,-2,1,1,1)), ((1,1,1,6),(1,1,1,-3)),
      ((3,7,8),(0,1,-1)), ((5,5,8),(-1,2,-1))],
}
H={7:(1,9,11),9:(1,4,7)}
SIG={7: [(1,0,3),(0,2,1),(1,0,0),(1,1,0)],
     9: [(1,3,0),(0,1,2),(1,0,0),(1,0,1)]}

def lists(s,i,v):
    a,n=EXPONENTS[s][i]
    N=14 if s==7 else 9
    f=gcd(N,*a)
    # When f=2, use the connected order-seven cover.
    assert f==1 or (i>=2 and s==7 and f==2)
    assert sum(a)%N==sum(n)==0
    assert len(a)==len(n)
    r=[Fraction((v*b)%N,N) for b in a]
    assert all(0<x<1 for x in r)
    d=sum(r)-1
    assert d.denominator==1 and 0<=d<=len(a)-2
    d=int(d)
    u=sorted((1-x+l)/m for x,m in zip(r,n) if m>0 for l in range(m))
    b=sorted((x+l)/(-m) for x,m in zip(r,n) if m<0 for l in range(-m))
    assert len(u)==len(b)
    return u+[2]*d,[-1]*d+b,d

def contradiction(ts):
    # A path is a series of forced lower bounds on a possible tuple k.
    start=(0,0,0)
    todo=deque([(start,[])])
    seen={start}
    while todo:
        k,path=todo.popleft()
        for i,j in permutations(range(3),2):
            nxt=bisect_right(ts[i][0],ts[j][1][k[j]])
            if nxt<=k[i]: continue
            step=path+[(j+1,i+1,nxt)]
            if nxt==len(ts[i][0]): return step
            h=tuple(nxt if z==i else k[z] for z in range(3))
            if h not in seen:
                todo.append((h,step))
                seen.add(h)
    raise AssertionError("A position survives")

def check():
    total=0
    for s in (7,9):
        R=H[s]
        for j in range(4):
            assert tuple(lists(s,j,v)[2] for v in R)==SIG[s][j]
        for c in (2,3):
            sig=[]
            for j in range(3):
                x,y,z=[SIG[s][i][j] for i in [0,1,c]]
                # Dimension of the (2,1) piece on W3 tensor W2 tensor W1.
                assert x*y*z==(3-x)*(2-y)*(1-z)==0
                sig.append(x*y*(1-z)+x*(2-y)*z+(3-x)*y*z)
            assert sig==([2,6*(c-2),3] if s==7 else [2,3,6*(c-2)])
            print('Conductor',s,'sign',c-2,'holomorphic dimensions',sig)
            for v in sorted(R+tuple((14 if s==7 else 9)-b for b in R)):
                ts=[lists(s,i,v) for i in [0,1,c]]
                cand=list(product(*[range(len(t[0])) for t in ts]))
                total+=len(cand)
                assert all(any(ts[i][0][k[i]]<=ts[j][1][k[j]]
                               for i,j in permutations(range(3),2)) for k in cand)
                path=contradiction(ts)
                print(v,len(cand),' '.join(f'{a}{b}{k}' for a,b,k in path))
    print("All",total,"position triples excluded.")
    print("At 13, order mod 7 is 2. Thus K7 splits completely and F7/K7 is inert.")
    assert 13%7==6 and 13%12==1

if __name__=="__main__":
    check()

