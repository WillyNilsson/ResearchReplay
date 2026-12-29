"""Exact narrow-strip checks for the three-bridge identity. Python 3 and SymPy.
Each pair (numerator,denominator) is tan(u/2) for the angle u of sa10.
The transfer acts on states of partial noncrossing matchings. Negative labels
S,T mark separate unresolved paths from bottom,top respectively. A connection
between two like labels or a closed loop has weight 0.
"""
from functools import lru_cache
from collections import defaultdict
from itertools import combinations_with_replacement
from math import prod
from sympy import cos, pi, QQ
K=QQ.algebraic_field(2*cos(pi/8))
one,zero=K.one,K.zero
w=K.unit
C=w/2
c=(w**3-3*w)/2
d=(w*w-2)/2
assert c*c+C*C==one and C*C-c*c==d
def row(num,den):
    sinu=one*2*num*den/(den**2+num**2)
    cosu=one*(den**2-num**2)/(den**2+num**2)
    a=c*(cosu**2-sinu**2)+2*C*sinu*cosu
    L=(C+a)/2
    v=C*cosu-c*sinu
    x=sinu*C-cosu*c
    return a, (one,d*v/L,(a-c)/(a+C),d*sinu/L,v*d*(cosu-sinu)/L,x*sinu/L)
def opposite(h):
    E,A,B,U,V,W=h
    return E,U,B,A,W,V

S,T=-2,-1
@lru_cache(None)
def layers(n):
 # tile labels in order (bottom,left,top,right)
 # index by mask of input occupancies
 # weights index 0 vacant,1=A,2=B,3=U,4=E,5=F
 opts=[(0,()),(1,((0,1),)),(1,((2,3),)),(2,((0,2),)),(2,((1,3),)),(3,((0,3),)),(3,((1,2),)),(4,((0,1),(2,3))),(5,((0,3),(1,2)))]
 out=defaultdict(list)
 for q,p in opts:
  a={r for e in p for r in e}
  out[int(0 in a),int(1 in a)].append((q,p,int(2 in a)))
 return out
@lru_cache(None)
def layerConfigs(n,mask,s=0,t=0):
 # nodes 0..n south-top stream, n+1..2n west,2n+1..3n east
 out=[]
 def rec(i,d,M,edges):
  if i==n:
   if d==t:out.append((tuple(M),tuple(edges)))
   return
  lab=[i,n+1+i,i+1,2*n+1+i]
  for q,p,up in layers(n)[d,int(i in mask)]:
   rec(i+1,up,M+[q],edges+[(lab[a],lab[b1])for a,b1 in p])
 rec(0,s,[],[])
 return out
def fold(edges,labels={}):
 A=defaultdict(list)
 for x,y in edges:A[x].append(y);A[y].append(x)
 out=[]
 for x in list(A):
  if x not in A or len(A[x])!=1:continue
  p=None;z=x
  while z in A:
   q=[v for v in A.pop(z) if v!=p]
   if not q:break
   p,z=z,q[0]
  r,w=sorted((labels.get(x,x),labels.get(z,z)))
  if r==w:return None
  if w>=0:out.append((r,w))
 if A:return None
 return tuple(sorted(out))
@lru_cache(None)
def step(n,state,s,t):
 mask=frozenset(v for pair in state for v in pair if v>=0)
 # different negative labels unique even with different incoming defects
 E=[];labels={0:S,n:T}
 for a,w in state:
  if a<0:labels[-w-1]=a
  E.append((a+n+1 if a>=0 else -w-1,w+n+1))
 labels.update({2*n+1+j:j for j in range(n)})
 out=[]
 for qs,es in layerConfigs(n,mask,s,t):
  h=fold(tuple(E)+es,labels)
  if h!=None:out.append((h,qs))
 return tuple(out)
@lru_cache(None)
def halfbasis(n,k):
 # fix T terminal defects on n slots
 if n==0:return ((),) if k==0 else ()
 def shift(q,j):
  return tuple(((a+j if a>=0 else a),x+j) for a,x in q)
 out=[shift(q,1) for q in halfbasis(n-1,k)]
 if k>0:
  for q in halfbasis(n-1,k-1):out.append(tuple(sorted(((T,0),)+shift(q,1))))
 for j in range(1,n):
  for p in halfbasis(j-1,0):
   for q in halfbasis(n-1-j,k):out.append(tuple(sorted(((0,j),)+shift(p,1)+shift(q,j+1))))
 return tuple(out)
@lru_cache(None)
def glue(v,u):
 if {x for e in v for x in e if x>=0}!={x for e in u for x in e if x>=0}:return False
 E=[];labels={};j=-1
 for a,y in v+u:
  if a<0:labels[j]=a;a=j;j-=1
  E.append((a,y))
 return fold(E,labels)==()

def solve(M,b):
    # Gaussian elimination with exact entries and no numerical tolerances.
    n=len(M)
    for i in range(n):
        k=next(k for k in range(i,n) if M[k][i])
        M[i],M[k]=M[k],M[i]
        b[i],b[k]=b[k],b[i]
        q=M[i][i]**(-1)
        M[i]=[x*q for x in M[i]]
        b[i]=b[i]*q
        for j in range(n):
            if j==i or not M[j][i]:continue
            f=M[j][i]
            M[j]=[x-f*y for x,y in zip(M[j],M[i])]
            b[j]=b[j]-f*b[i]
    return b

def strip(X):
    n=len(X)
    @lru_cache(None)
    def columns(u,s,t):
        out=defaultdict(lambda:zero)
        for v,qs in step(n,u,s,t):
            out[v]+=prod((h[q] for h,q in zip(X,qs)),start=one)
        return out
    def advance(q,s,t):
        out=defaultdict(lambda:zero)
        for u,w in q.items():
            for v,h in columns(u,s,t).items():out[v]+=w*h
        return out
    def resolvent(k,rhs):
        basis=halfbasis(n,k)
        M=[[one*(u==v)-columns(u,0,0).get(v,zero) for u in basis]for v in basis]
        b=[rhs.get(u,zero) for u in basis]
        if k==0:
            assert basis[0]==()
            M[0]=[one]+[zero]*(len(M)-1)
        assert not set(rhs).difference(basis)
        return dict(zip(basis,solve(M,b)))
    P=resolvent(0,{():one})
    H=[P]
    for k in (1,2,3):
        H.append(resolvent(k,advance(H[-1],0,1)))
    A=advance(P,0,1)
    K2=resolvent(2,advance(A,0,1))
    return H,[P,A,K2],advance

def checks(input_rows):
    params=[row(*r) for r in input_rows]
    for i,(a,_) in enumerate(params):
        assert a!=c
        for b,_ in params[:i]:
            assert a*a+b*b+2*d*a*b-d*d
            assert a*a+b*b-one
    X=[h for _,h in params]
    H,L,advance=strip(X)
    J,R,_=strip([opposite(h) for h in X])
    def mass(left,right,bits):
        p=left
        for top in bits:p=advance(p,1,top)
        return sum((s*t for v,s in p.items()for u,t in right.items() if glue(v,u)),zero)
    # Three bottom sources at 0,1,2. Free top terminals in the two
    # exterior strips and the indicated subset of these three columns.
    G3=zero
    for m in range(8):
        bits=[(m>>i)&1 for i in range(3)]
        for a in range(4-sum(bits)):
            G3+=mass(H[a],J[3-a-sum(bits)],bits)
    # Two bottom sources at 0,1. An adjacent pair on top beginning at
    # y<=-2, y=-1, y=0, y=1, y>=2 respectively.
    G22=sum((mass(L[a],R[b],bits) for a,b,bits in
               [(2,0,(0,0)),(1,0,(1,0)),(0,0,(1,1)),(0,1,(0,1)),(0,2,(0,0))]),zero)
    assert G3 and G3==G22
if __name__=="__main__":
    grid=[(1,4),(1,3),(2,7),(3,8)]
    assert len({row(*p)[0]for p in grid})==4
    for n in range(1,5):
        cases=list(combinations_with_replacement(grid[:5-n],n))
        for X in cases:checks(X)
        print(f"N={n}. Verified {len(cases)} exact cases.")
