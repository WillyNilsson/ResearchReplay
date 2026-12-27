"""Numerical, independent check of the binary and all-label optima on pure barbells.
Walks move at rate 1. This file is not needed to prove an estimate.
"""
import math
from collections import defaultdict
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.linalg import spsolve
def successors(a,b,L,i,j,m):
 # i,j are counts off each distinguished vertex of the occupied sites within its clique.
 # m is the occupation mask along the path 0..L, including both distinguished vertices.
 for p,(c,v) in enumerate([(a,i),(b,j)]):
  z=p*L; q=1<<z
  used=bool(m&q)
  ii=i-(p==0);jj=j-(p==1)
  if v:
   # Movement between indistinguishable ordinary sites is invisible unless it coalesces.
   if v>1:yield (ii,jj,m),v*(v-1)/(c-1)
   yield (ii,jj,m|q),v/(c-1)
  if used:
   if v:yield (i,j,m^q),v/c
   if v<c-1:yield (i+(p==0),j+(p==1),m^q),(c-1-v)/c
   yield (i,j,(m^q)|(1<<(z+1-2*p))),1/c
 for z in range(1,L):
  q=1<<z
  if m&q:
   yield (i,j,(m^q)|(q>>1)),.5
   yield (i,j,(m^q)|(q<<1)),.5
def solve(a,b,L):
 assert min(a,b)>=2 and L>=1
 N=a+b+L-1
 buckets=defaultdict(list)
 for i in range(a):
  for j in range(b):
   for m in range(1<<(L+1)):
    buckets[i+j+m.bit_count()].append((i,j,m))
 val={s:np.zeros(2) for s in buckets[1]}
 for j in range(2,N+1):
  states=buckets[j]; n=len(states)
  idx={s:i for i,s in enumerate(states)}
  X,Y,Z=[],[],[]
  reward=1-(math.comb(N//2,j)+math.comb((N+1)//2,j))/math.comb(N,j)
  rhs=np.tile([1.,reward],(n,1))
  for i,s in enumerate(states):
   tot=0.
   for r,p in successors(a,b,L,*s):
    tot+=p
    if r in idx:
     X.append(i);Y.append(idx[r]);Z.append(-p)
    else:
     rhs[i]+=p*val[r]
   X.append(i);Y.append(i);Z.append(tot)
  A=coo_matrix((Z,(X,Y)),shape=(n,n)).tocsc()
  sol=spsolve(A,rhs)
  assert np.max(np.abs(A@sol-rhs))<1e-8
  val=dict(zip(states,sol))
 return val[(a-1,b-1,(1<<(L+1))-1)]
if __name__=='__main__':
 for N in range(6,23):
  n=N//3
  for a,b in [(n,n),(n,n+1),(n+1,n+1)]:
   L=N+1-a-b
   print(N,a,b,L,*solve(a,b,L),flush=True)
