"""Exact rational flow constraints, plus floating entropy checks. Standard library."""
from fractions import Fraction as F
from math import log, sqrt, fsum
from random import Random
rng=Random(81379)
def check(m,c,d,p,old=False):
    I=range(len(m))
    a=[[c[i][j]/m[i] for j in I] for i in I]
    u=[p[i]/m[i] for i in I]
    v=[sum(u[j]*c[j][i] for j in I) for i in I]
    f=[[d[i][j]*min(u[i],u[j]) if i!=j else F(0) for j in I] for i in I]
    y=[[c[i][j]*max(u[i]-u[j],F(0)) for j in I] for i in I]
    S=[sum(row) for row in f]
    alpha=[max(F(0),1-(p[i]-sum(y[i]))/S[i]) if S[i] else F(0) for i in I]
    assert all(0<=x<=1 for x in alpha)
    h=[[y[i][j]+(1-max(alpha[i],alpha[j]))*f[i][j] for j in I] for i in I]
    for i in I:h[i][i]=p[i]-sum(h[i])
    assert all(sum(h[i])==p[i] and min(h[i])>=0 and sum(row[i] for row in h)==v[i] for i in I)
    X=W=chi=0
    for i in I:
        for j in I:
            if i==j or not d[i][j]: continue
            delta=c[i][j]-d[i][j]
            if u[i]>u[j]:
                X+=delta**2/d[i][j]*(u[i]-u[j])**2/u[i]
                W+=float(delta**2/d[i][j])*(sqrt(u[i])-sqrt(u[j]))**2
    for i in I:
        for j in I:
            base=u[i]*d[i][j]
            if base:chi+=(h[i][j]-base)**2/base
            else:assert h[i][j]==0
    b=min(d[i][i]/m[i] for i in I)
    if old:
        assert chi*b>6*X
        print("v1 chi failure",float(chi*b), (1+sqrt(2))**2*float(X))
    t=(1-b)/(2*b)
    off=removed=mass=diag=F(0)
    for i in I:
        if not p[i]:continue
        row=F(0)
        for j in I:
            if i==j or not d[i][j]:continue
            base=u[i]*d[i][j]
            trial=y[i][j]+f[i][j]
            row+=(trial-base)**2/base
            removed+=(trial-h[i][j])**2/base
            mass+=trial-h[i][j]
            off+=(base-h[i][j])**2/base
        assert 2*alpha[i]*S[i]<=t*row
        g=max(0,p[i]-sum(y[i])-S[i])
        base=u[i]*d[i][i]
        assert g<=h[i][i]
        diag+=(g-base)**2/base
    assert removed<=mass<=2*sum(x*z for x,z in zip(alpha,S))<=t*X
    excess=sum(x*z for x,z in zip(alpha,S))
    assert 0<=mass-excess<=t*X/2
    assert diag<=2*t*X
    assert off<=(1+sqrt(t))**2*float(X)+1e-10
    assert chi*b<=off
    assert float(X)<=4*W+1e-10
    delta=fsum(float(p[i])*log(p[i]/m[i]) for i in I if p[i])-fsum(float(v[i])*log(v[i]/m[i]) for i in I if v[i])
    energy=fsum(float(c[i][j])*(sqrt(u[i])-sqrt(u[j]))**2 for i in I for j in range(i))
    assert 2*energy<=(1+1/sqrt(min(a[i][i] for i in I)))**2*delta+1e-10
    def kl(x,y):
        return fsum(float(a)*log(a/b) for a,b in zip(x,y) if a)
    cost=fsum(kl(h[i],[u[i]*d[i][j] for j in I]) for i in I)
    q=[F(1,len(m)) for i in I]
    qq=[sum(q[i]*d[i][j]/m[i] for i in I) for j in I]
    assert kl(v,qq)<=kl(p,q)+cost+1e-10
    assert cost<=float(off+diag)+float(mass-excess)*log(1/b)+1e-10
    assert cost<=float(chi)+1e-10
    for i in I:
        for j in I:
            assert h[i][j]-h[j][i]==c[i][j]*(u[i]-u[j])
    return sum(x>0 for x in alpha)
def matrix(m,edges):
    A=[[F(0) for _ in m] for _ in m]
    for i,j,w in edges:A[i][j]=A[j][i]=F(w)
    for i,x in enumerate(m):
        A[i][i]=x-sum(A[i])
        assert A[i][i]>0
    return A
m=[F(10)]*3
assert check(m,matrix(m,[(0,1,8),(0,2,1)]),matrix(m,[(0,1,1),(0,2,8)]),[F(1,2),F(0),F(1,2)])>0
print('Three-state overflow repaired')
count=0
for i in range(600):
    n=rng.randrange(2,8)
    E=[(j,k) for j in range(n) for k in range(j) if rng.random()<.7]
    P=[(j,k,rng.randrange(1,30)) for j,k in E if rng.random()<.9]
    Q=[(j,k,rng.randrange(1,30)) for j,k in E]
    m=[F(max(sum(w for j,k,w in A if x in (j,k)) for A in [P,Q])+rng.randrange(1,5)) for x in range(n)]
    p=[F(rng.randrange(0,5)) for x in m]
    if not sum(p):p[0]=F(1)
    count+=check(m,matrix(m,P),matrix(m,Q),[x/sum(p) for x in p])
print('600 reversible cases passed, rows requiring repair:',count)
for K,b,e in [(20,F(3,100),F(1,10000)),(64,F(1,64),F(1,64**3))]:
    m=[F(1)]*(2*K+1)
    def star(a,z):
        return matrix(m,[(0,i,a) for i in range(1,K+1)]+[(i,i+K,z) for i in range(1,K+1)])
    check(m,star(e,1-2*e),star((1-b)/K,(1-b)*(1-F(1,K))),[F(1,K+1)]*(K+1)+[F(0)]*K,K==20)
# Compressed star. log(10)>2, log(2)<1, (1+sqrt(2))^2<6.
K=10**60
b=F(1,K)
w=K*(1-2*b**3-(1-b)**2)**2/(1-b)**2
assert (1-2*b*b)*120-1>24*w/b
print("41 and 129 states passed. Exact compressed star rules out v1 path constant.")
