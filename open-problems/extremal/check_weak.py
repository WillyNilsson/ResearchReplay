"""Finite exact tests of the two-chain reduction in Part II of extremal.tex.
Uses rational linear algebra on subsets, including asymmetric internal rates.
A bridge with constant cross intensity gives a useful counterexample to
one auxiliary inequality in the original draft. This is no formal proof.
"""
from random import Random
from itertools import product
from sympy import Matrix, Rational as Fr, eye, ones, zeros, diag

def solve(Q, T, rewards):
    """Solve A f = reward on transient occupied sets (zero boundary)."""
    T = [tuple(x) for x in T]
    ids = {x:i for i,x in enumerate(T)}
    n=Q.rows; assert Q.cols==n
    A = zeros(len(T)); b = Matrix([rewards(x) for x in T])
    for i,x in enumerate(T):
        for u in x:
            for v in range(n):
                if u==v or not Q[u,v]:continue
                y=tuple(sorted((set(x)-{u})|{v}))
                A[i,i]+=Q[u,v]
                if y in ids:A[i,ids[y]]-=Q[u,v]
    F = A.inv(method='DM')*b
    return {x:list(F[i,:]) for i,x in enumerate(T)}

def subsets(n):
    return [tuple(i for i in range(n) if (s>>i)&1) for s in range(1,2**n)]

def test(Q,n1):
    n=Q.rows
    nf=n-n1
    V=(range(n1),range(n1,n)); both=lambda x:any(u<n1 for u in x) and any(u>=n1 for u in x)
    T=subsets(n); ell=[]; phi=[]; ex=[]; S=[]; Z=[]
    Q0=Q.copy()
    for u,v in product(*V):Q0[u,v]=Q0[v,u]=0
    lam=(Q-Q0)*ones(n,1)
    for i in (0,1):
        m=len(V[i]); A=Q0.extract(V[i],V[i]); A-=diag(*list(A*ones(m,1)))
        pi=(ones(m)-A.T).inv()*ones(m,1)
        assert sum(pi)==1 and (pi.T*A).is_zero_matrix
        l=lam.extract(V[i],[0]); e=(pi.T*l)[0]; ell.append(e)
        f=(A+ones(m,1)*pi.T).inv()*(l-e*ones(m,1))
        assert A*f==l-e*ones(m,1)
        phi.extend(list(f))
        if m==1: S.append(0);Z.append(f[0]);continue
        def rewards(x):
            z=0
            if len(x)==2:
                for u,v in (x,x[::-1]):
                    z+=Q0[u,v]*f[v-V[i].start]
            return [1,z]
        W=solve(Q0,[x for x in T if len(x)>1 and set(x)<=set(V[i])],rewards)
        S.append(W[tuple(V[i])][0]);Z.append(W[tuple(V[i])][1])
    d=1/sum(ell);a=sum(S)
    U=tuple(range(n))
    if n==2:p=0
    else:p=solve(Q0,[x for x in T if len(x)>2 and both(x)],lambda x:[sum(lam[u] for u in x)])[U][0]
    F={x:f[0] for x,f in solve(Q,[x for x in T if len(x)>1],lambda x:[1]).items()}
    assert p<=Fr(1,8)
    T0=F[U]; assert (1-4*p)*T0<=2*a+d
    B=max([f for x,f in F.items() if not both(x)]+[0])
    D={x:f for x,f in F.items() if len(x)==2 and both(x)}
    assert max(D.values())>=d and min(D.values())<=d+B
    residual=[]
    for (u,v),f in D.items():
        err=abs(T0-f-d*(ell[0]*S[0]+ell[1]*S[1]+Z[0]+Z[1]-phi[u]-phi[v]))
        assert err<=13*p*a+28*p*p*d
        residual.append(err/(p*a+p*p*d) if p else 0)
    return p,d,min(D.values()),max(residual)

if __name__=='__main__':
    Q=Matrix([[0,1,1,1],[1,0,1,1],[1,1,0,1],[1,1,1,0]])
    for u,v in product(range(2),range(2,4)):Q[u,v]=Q[v,u]=Fr(1,200)
    p,d,D,r=test(Q,2)
    assert D>d
    print('Constant-intensity 2+2 example: p =',p,'d =',d,'D_- =',D,'D_--d =',D-d)
    rng=Random(27)
    for i,j in [(1,1),(1,3),(2,2),(2,3),(3,3),(3,2),(3,1)]:
        rel=[]
        for _ in range(12):
            q=Matrix(i+j,i+j,lambda u,v: 0 if u==v else Fr(rng.randint(1,7),1000 if ((u<i)!=(v<i)) else 1))
            p,d,D,r=test(q,i); rel.append(float(r))
        print('Directed %d+%d: max observed |error|/(pa+p^2d) over 12 rational test chains = %.7f'%(i,j,max(rel)))
