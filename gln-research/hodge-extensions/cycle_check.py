"""Finite exact calculations for the Weil eightfold note. No categorical input is certified."""
from itertools import product, combinations
from math import comb
from fractions import Fraction as Q
import random

def bits(s): return tuple(map(int,s))
def comp(v): return tuple(1-x for x in v)
A,B,C,D=map(bits,['0000','1100','1010','1001'])
pairs=[A,B,C,D]
label={A:D, B:comp(D), C:A, D:A}
sign={A:1,B:1,C:-1,D:1}
V=pairs+[comp(v) for v in pairs]
for v in pairs:
    label[comp(v)]=label[v]
    sign[comp(v)]=sign[v]
def changed(v,w):
    return [j for j in range(4) if v[j]!=w[j]]
def ext(v,w):
    return all(v[j]!=w[j] or label[v][j]==label[w][j] for j in range(4))
edges=[(A,D),(B,C),(C,D),(C,comp(D))]
actual={frozenset((v,w)) for v,w in combinations(V,2) if ext(v,w) and len(changed(v,w))==2}
assert actual=={frozenset((v,w)) for v,w in edges} | {frozenset((comp(v),comp(w))) for v,w in edges}
ranks=[0]*5
for v,w in product(V,repeat=2):
    if not ext(v,w): continue
    e=changed(v,w)
    r=sum(v[j] for j in e)
    k=r+(sum(w)-sum(v))//2
    assert k==len(e)//2
    for b in range(5-len(e)):
        if sign[v]*sign[w]*(-1)**(r+b)==1:
            ranks[k+b]+=comb(4-len(e),b)
assert ranks==[8,16,56,16,8]
print('Dimensions after Fourier invariants:',[i//2 for i in ranks])
for j in range(4):
    # Exponents are in powers of b with b^2=a=-i.
    diagonal=4*3*2
    complementary=0
    for v in pairs:
        ratio=1-2*v[j]
        assert (ratio+1-2*comp(v)[j])%8==0
        multiplier=ratio+2*v[j]+4*label[v][j]
        assert multiplier%8==(1+4*label[v][j])%8
        complementary+=multiplier
    assert (diagonal+complementary-2*14)%8==4
print('Each one-coordinate Gaussian CM automorphism has normalized determinant -1.')
for v in V:
    through=[w for w in V if frozenset((v,w)) in actual and frozenset((w,comp(v))) in actual]
    assert len(through)==(2 if v in [C,D,comp(C),comp(D)] else 0)
for i,j in combinations(range(4),2):
    for relation in [0,1]:
        assert sum((v[i]^v[j])==relation for v in pairs)==2
for v,w in edges:
    i,j=changed(v,w)
    assert {q for q in V if (q[i]^q[j])==(v[i]^v[j])}=={v,w,comp(v),comp(w)}
print('The four return coordinates and two complementary products have the claimed supports.')

def mat(n,f): return [[f(i,j) for j in range(n)] for i in range(n)]
def transpose(A): return [list(z) for z in zip(*A)]
def add(A,B): return [[x+y for x,y in zip(a,b)] for a,b in zip(A,B)]
def neg(A): return [[-x for x in a] for a in A]
def mul(A,B): return [[sum(x*y for x,y in zip(a,b)) for b in transpose(B)] for a in A]
def double(A,B): return mat(8,lambda i,j:(A if i<4 else B)[i%4][j%4] if i//4==j//4 else 0)
def direct(A,B): return mat(8,lambda i,j:A[i%4][j%4] if i//4==j//4 else (-1 if i<4 else 1)*B[i%4][j%4])
G=mat(8,lambda i,j:int(abs(i-j)==4))
zero=mat(8,lambda i,j:0)
rng=random.Random(2226)
for it in range(100):
    M,N=[mat(4,lambda i,j:rng.randrange(-10,11)) for _ in range(2)]
    skew=add(M,neg(transpose(M)))
    sym=add(N,transpose(N))
    b=double(skew,neg(skew))
    c=double(sym,sym)
    assert add(add(add(b,neg(mul(G,c))),mul(c,G)),mul(mul(G,b),G))==zero
    cp=transpose(add(c,mul(G,b)))
    assert cp==direct(sym,skew)==transpose(cp)
    assert add(mul(G,cp),neg(mul(cp,G)))==add(b,b)
    # Multiaffine curvature vanishing after insertion of the secant roots
    for s in (1j,-1j):
        assert all(skew[i][j]+s*sym[j][i]-s*sym[i][j]+s*s*skew[i][j]==0
                   for i,j in combinations(range(4),2))
print('The two transforms and the curvature cancellation passed.')

# Complex numbers below are dyadic integers/rationals of absolute value <64.
for s,t in product((1j,-1j),repeat=2):
    rk=s*t-1
    # Degree 2 given by (x,y,z) for symmetric matrix [[x,y],[y,z]].
    x,y,z=-t,1+rk/2,-s
    # Degree 4 of exp(G/2)*transform starts at 1.
    top=1-1-rk/4
    if s==t:
        assert rk==-2 and [x,y,z]==[rk*s/2,0,rk*s/2] and top==rk*(s/2)**2
    else:
        assert rk==0 and [x,y,z]==[s,1,t] and top==0
assert (2+1j)**8!=(2-1j)**8
print('Paired exponential Fourier transforms passed.')

# Lie rank over Q using a row echelon basis of brackets.
def block(U,lower):
    return mat(8,lambda i,j: U[i%4][j%4] if i//4==int(lower) and j//4==int(not lower) else 0)
generators=[]
for lower in [False,True]:
    for k in range(4):
        generators.append(block(mat(4,lambda i,j:int(i==j==k)),lower))
    for k,l in [(0,1),(1,2),(2,3),(0,3)]:
        generators.append(block(mat(4,lambda i,j:int((i,j)==(k,l))+(-1 if k==0 and l==3 else 1)*int((i,j)==(l,k))),lower))
basis={}
queue=generators[:]
while queue:
    W=queue.pop()
    r={8*i+j:Q(z) for i,a in enumerate(W) for j,z in enumerate(a) if z}
    while r and min(r) in basis:
        e=min(r); c=r[e]
        for j,z in basis[e].items():
            y=r.get(j,Q(0))-c*z
            if y: r[j]=y
            elif j in r: del r[j]
    if not r: continue
    e=min(r)
    basis[e]={i:z/r[e] for i,z in r.items()}
    for U in generators:
        queue.append(add(mul(U,W),neg(mul(W,U))))
assert len(basis)==63
print('The generated Lie algebra has dimension',len(basis))
