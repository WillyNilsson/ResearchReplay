"""Finite sanity checks for the two path identities. Requires NumPy.
Tests only. These computations do not verify a general inequality.
"""
from itertools import product
import numpy as np
rng = np.random.default_rng(20261228)
err = 0.0
def check(a, b):
    global err
    err = max(err, float(np.max(np.abs(a-b))))
    assert np.allclose(a,b,rtol=3e-10,atol=3e-11), (a,b)
def seqs(n,m):
    for x in product(range(n),repeat=m+1):
        if all(i!=j for i,j in zip(x,x[1:])):
            yield x
for test in range(25):
    n=3
    pi=rng.uniform(.1,2,n)
    pi/=pi.sum()
    w=rng.uniform(.01,1,(n,n))
    w=(w+w.T)/2
    np.fill_diagonal(w,0)
    b=w/pi[:,None]
    p=rng.choice([1.,1.5,2.,3.])
    d=np.abs(np.subtract.outer(np.array([0.,.6,1.5]),np.array([0.,.6,1.5])))
    if test%3==0:
        d=np.abs(np.subtract.outer(np.array([0.,0.,1.5]),np.array([0.,0.,1.5])))
    l=rng.uniform(.3,2.)
    v=rng.uniform(.03,3.,n)
    D=1+b.sum(axis=1)
    Q=b/D[:,None]
    z=np.exp(-(d/l)**p)
    g=np.linalg.solve(np.diag(D)-b*z,v)
    m=pi*v*g
    bnew=b*z*g[None,:]/v[:,None]
    Dnew=1+bnew.sum(axis=1)
    check(Dnew,D*g/v)
    check(m[:,None]*bnew,(m[:,None]*bnew).T)
    assert (m[:,None]*bnew*d**p).sum()<=l**p*m.sum()+1e-8
    R=np.linalg.inv(np.diag(D)-b)
    threshold=rng.choice([.35,.8,1.3])
    mu=np.zeros((8,n))
    # Coefficients by total number of steps, independently of total path length.
    lhs=np.zeros((8,n,n))
    rhs=np.zeros_like(lhs)
    mid=np.zeros_like(lhs)
    for k in range(8):
        for x in seqs(n,k):
            a,c=x[0],x[-1]
            prob=pi[a]
            other=m[a]
            wt=v[a]*v[c]
            for i,j in zip(x,x[1:]):
                prob*=Q[i,j]
                wt*=z[i,j]
                other*=bnew[i,j]/Dnew[i]
            check(other/Dnew[c],prob*wt/D[c])
            mid[k,a,c]+=prob/D[c]
            i=next((i for i in range(k+1) if d[a,x[i]]>=threshold),k+1)
            j=next((j for j in range(k,-1,-1) if d[c,x[j]]>=threshold),-1)
            if i==k: mu[k,c]+=prob
            if i<=j: lhs[k,x[i],x[j]]+=prob/D[c]
    for k in range(8):
        for i in range(k+1):
            for j in range(k-i+1):
                rhs[k]+=(mu[i]/pi)[:,None]*mid[k-i-j]*(mu[j]/pi)[None,:]
    check(lhs,rhs)
    assert (mu.sum(axis=0)@R<=pi+1e-10).all()
print("25 reversible chains, path lengths 0 through 7. Maximum absolute error:",err)
