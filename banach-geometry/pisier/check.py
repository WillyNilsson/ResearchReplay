"""Finite regressions only. Uses just the Python standard library."""
from fractions import Fraction as F
from random import Random
from math import sqrt
rng=Random(423)
def mul(A,x): return [sum(a*b for a,b in zip(row,x)) for row in A]
def star(A): return [[z.conjugate() for z in col] for col in zip(*A)]
def norm(x): return sqrt(sum(abs(z)**2 for z in x))
def close(x,y): assert norm([u-v for u,v in zip(x,y)])<1.e-10
for n in range(1,10):
    for trial in range(30):
        T=[[complex(rng.randint(-6,6),rng.randint(-6,6) if trial%2 else 0) for j in range(n)] for i in range(n)]
        den=max(1,max(sum(map(abs,row)) for row in T+star(T)))
        T=[[z*.95/den for z in row] for row in T]
        a=[1.0]*n
        b=[1.0]*n
        for _ in range(15):
            a,b=([1+v for v in mul([[abs(z) for z in row] for row in A],x)] for A,x in [(T,b),(star(T),a)])
        U=[[0j]*n for _ in range(n*n+2*n)]
        V=[[0j]*n for _ in U]
        for i in range(n):
            for j in range(n):
                z=T[i][j]
                U[i*n+j][j]=(z/abs(z) if z else 1)*sqrt(abs(z)*a[i]/b[j])
                V[i*n+j][i]=sqrt(abs(z)*b[j]/a[i])
        for off,A in enumerate([U,V]):
            for i,col in enumerate(star(A)):
                A[n*n+off*n+i][i]=sqrt(1-norm(col)**2)
        for j in range(n):
            x=[int(i==j) for i in range(n)]
            close(mul(star(U),mul(U,x)),x)
            close(mul(star(V),mul(V,x)),x)
            close(mul(star(V),mul(U,x)),mul(T,x))
        x=[complex(rng.random(),rng.random()) for _ in range(n)]
        y=mul(T,x)
        R=lambda v:mul(star(T),mul(T,v))
        u,v=mul(U,x),mul(V,y)
        assert norm([(a+b)/2 for a,b in zip(u,v)])+1e-10>=norm(y)
        diff=lambda a,b:norm([p-q for p,q in zip(a,b)])
        assert diff(u,v)+1e-10>=diff(x,R(x))
        z=x
        for k in range(1,8):
            z=R(z)
            assert diff(x,z)<=k*diff(x,R(x))+1e-10
for n in range(2,42):
    H=[[F(1,i-j) if i!=j else F(0) for j in range(n)] for i in range(n)]
    assert sum(sum(map(abs,row)) for row in H)/n==2*sum(F(1,k) for k in range(1,n))-F(2*(n-1),n)
    for i,row in enumerate(H):
        assert sum(z*(1 if j<=i else -1) for j,z in enumerate(row))==sum(map(abs,row))
print('270 real/complex matrix tests passed, including 1890 telescoping checks (floating point).')
print('40 discrete Hilbert matrices passed the exact row-sign and average checks.')
