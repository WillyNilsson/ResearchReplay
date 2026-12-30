"""Finite tests for the conductor-nine pencil. Independent of the author's code."""
from fractions import Fraction as Fr
from itertools import product, permutations

def multiply(A,B):
    return tuple(tuple(sum(A[i][k]*B[k][j] for k in (0,1))
                       for j in (0,1)) for i in (0,1))

def transpose(A):
    return tuple(zip(*A))

def det(A):
    return A[0][0]*A[1][1]-A[0][1]*A[1][0]

def subtract(A,B):
    return tuple(tuple(A[i][j]-B[i][j] for j in (0,1)) for i in (0,1))

def A(q):
    return (((-q,0),(1,1)),((1,q),(0,-q)))

def normalized(g,q):
    return tuple(tuple(v/q for v in row) for row in multiply(g,g))

# All expressions tested here are Laurent polynomials in q with exponents
# between -6 and +6. Distinct nonzero samples > 12 suffice by interpolation.
for j in range(1,18):
    q = Fr(j)
    x = q+1/q
    B = ((2+x,1+q),(1+1/q,2+x))
    assert det(B)==(x+2)*(x+1)
    for Gbar,G in zip(A(1/q),A(q)):
        assert multiply(transpose(Gbar),multiply(B,G))==B
    a,b = (normalized(G,q) for G in A(q))
    commutator=subtract(multiply(a,b),multiply(b,a))
    Delta=3*x*x-x**3-4
    assert multiply(commutator,commutator)==((Delta,0),(0,Delta))
    assert Delta==-(x-2)**2*(x+1)
    assert Delta*(x+2)==-(x+1)*(x-2)**2*(1+q)*(1+1/q)
print('Hermitian form and commutator identities pass Laurent interpolation.')

# Independent Burnside trace in the group ring of C9. Evaluate at a
# primitive ninth root only at the very end. Vectors are multiplicities.
zero=(0,)*9
one=(1,)+(0,)*8
H1=(0,2,2,1,2,2,1,2,2)
U0=(0,2,2,1,1,1,0,0,0)
U1=(0,2,2,2,1,1,1,0,0)
def add(a,b):
    return tuple(x+y for x,y in zip(a,b))
def scale(n,a):
    return tuple(n*x for x in a)
def convolution(a,b):
    return tuple(sum(a[i]*b[(k-i)%9] for i in range(9)) for k in range(9))
def twist(a,s):
    return tuple(sum(a[i] for i in range(9) if (s*i-k)%9==0) for k in range(9))
def cycles(p):
    remaining=set(range(len(p)))
    out=[]
    while remaining:
        i=min(remaining)
        c=[]
        while i in remaining:
            c.append(i)
            remaining.remove(i)
            i=p[i]
        out.append(c)
    return out

# Independently close the three phase generators under addition.
gens=[(3,6,0),(0,3,6),(-2,1,1)]
phases={(0,0,0)}
while True:
    new=phases|{tuple((g[i]+h[i])%9 for i in range(3)) for g in phases for h in gens}
    if new==phases:
        break
    phases=new
assert len(phases)==27
def averaged(character,degree,canonical=False):
    total=zero
    for p in permutations(range(3)):
        cs=cycles(p)
        for g in phases:
            chars={0:one}
            for c in cs:
                length=len(c)
                s=sum(g[i] for i in c)
                tmp={}
                for old,Y in chars.items():
                    for i,V in enumerate(character):
                        k=old+i*length
                        term=scale((-1)**((length-1)*i),convolution(Y,twist(V,s)))
                        tmp[k]=add(tmp.get(k,zero),term)
                chars=tmp
            total=add(total,scale((-1)**(3-len(cs)) if canonical else 1,chars.get(degree,zero)))
    # Reduce x^6+x^3+1.
    reduced=[total[i]-total[6+i%3] for i in range(6)]
    assert not any(reduced[1:]) and reduced[0]%162==0
    return reduced[0]//162
assert averaged([one,H1,one],3)==16
assert averaged([one,H1,one],1)==0
assert averaged([U1],0,True)==0
assert averaged([U0,one],1,True)==0
print('All 162 signed traces give invariant H^3 rank 16 and both residue terms zero.')
assert (162+3*(-36)+2*9)//6==12
assert (162+3*(-36)+6*9)//18==6
print('Topological quotient Euler numbers are 12 and 6.')
