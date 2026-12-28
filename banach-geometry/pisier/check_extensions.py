"""Finite exact arithmetic regressions only, Python 3 standard library."""
from fractions import Fraction as F
from random import Random
rng = Random(727)
def solve(A,y):
    B=[list(row)+[b] for row,b in zip(A,y)]
    for i in range(len(B)):
        p=B[i][i]
        B[i]=[x/p for x in B[i]]
        for k in range(len(B)):
            if k!=i:
                f=B[k][i]
                B[k]=[x-f*z for x,z in zip(B[k],B[i])]
    return [row[-1] for row in B]
for n in range(2,12):
    # a is a unit demand between endpoints. b is the path with
    # conductances >= n-1 so Cauchy gives E_a <= E_b.
    mu=[F(1,2*n)+F(int(i in (0,n-1)),4) for i in range(n)]
    assert sum(mu)==1
    for _ in range(15):
        b=[F(rng.randrange(n-1,4*n)) for i in range(n-1)]
        h=[F(rng.randrange(-50,51),50) for i in range(n)]
        lam=F(rng.randrange(1,300),rng.randrange(1,60))
        mat=[[F(i==j) for j in range(n)] for i in range(n)]
        for i,w in enumerate(b):
            for j,k in ((i,i+1),(i+1,i)):
                mat[j][j]+=lam*w/mu[j]
                mat[j][k]-=lam*w/mu[j]
        z=solve(mat,h)
        assert max(map(abs,z))<=1
        assert sum(m*x for m,x in zip(mu,h))==sum(m*x for m,x in zip(mu,z))
        assert 4*lam*(z[0]-z[-1])**2<=sum(m*x*x for m,x in zip(mu,h))
        cost=sum(w*abs(x-y) for w,x,y in zip(b,h,h[1:]))
        assert sum(m*abs(x-y) for m,x,y in zip(mu,z,h))<=2*lam*cost
print('150 exact resolvent examples passed.')
for i in range(1,101):
    a=F(i,100)
    assert 1+1/a+1+F(2,3)+F(8,9)/a+1<=6/a
    for j in range(101):
        b=F(j,100)
        assert (1-a*b)**2-(1-a*a)*(1-b*b)==(a-b)**2
print('100 transfer constants and 10100 connector identities passed.')
