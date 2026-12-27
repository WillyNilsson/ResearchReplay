"""Finite numerical checks for harmonic.tex.

The asymptotic statements are proved on paper. This script checks finite-chain
identities independently, exercises the examples and checks scale arithmetic.
Run with Python 3, NumPy and SciPy.
"""
if not __debug__:
    raise RuntimeError("Run without -O so that all numerical checks are enabled.")
import os
for name in ['OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','OMP_NUM_THREADS']:
    os.environ[name] = '1'
import math
from itertools import combinations
import numpy as np
from scipy import sparse
from scipy.sparse.linalg import splu
from scipy.linalg import eigh
from scipy.optimize import brentq
from scipy.spatial.distance import pdist

def graph(edges, masses=None):
    n = 1+max(max(e[:2]) for e in edges)
    c = np.zeros((n,n))
    for e in edges:
        x,y = e[:2]
        assert x!=y and not c[x,y]
        c[x,y]=c[y,x]=1. if len(e)==2 else float(e[2])
    if masses is None: masses = c.sum(axis=1)
    Q = c / np.array(masses)[:,None]
    return Q-np.diag(Q.sum(axis=1)), np.array(masses)/sum(masses)

def verify(label,Q,p):
    n=len(p)
    assert np.min(p)>0 and np.abs(p@Q).max()<2.e-8
    pi=np.outer(np.ones(n),p)
    G=(np.linalg.inv(pi-Q)-pi)/p
    g=np.diag(G)
    assert np.allclose(G,G.T,atol=2.e-6,rtol=2.e-6)
    R=g[None,:]+g[:,None]-2*G
    conduct=p[:,None]*Q
    np.testing.assert_allclose((R*conduct).sum()/2,n-1,rtol=1.e-6)
    np.testing.assert_allclose(G@(-conduct)@G,G,rtol=2.e-6,atol=1.e-5)
    for z in range(n):
        S=np.arange(n)!=z
        h=np.linalg.solve((-Q)[np.ix_(S,S)],np.ones(n-1))
        np.testing.assert_allclose(g[z]-G[S,z],h,rtol=1.e-6,atol=1.e-5)
        np.testing.assert_allclose(p[S]@h,g[z],rtol=1.e-6)
    # Product generator killed at the diagonal. Compute both the mean
    # killing times and the harmonic extension of the terminal value g(Z).
    A=sparse.kronsum(-sparse.csr_matrix(Q),-sparse.csr_matrix(Q),format="csr")
    diag=np.arange(n)*(n+1)
    ok=np.setdiff1d(np.arange(n*n),diag)
    lu=splu(A[ok][:,ok].tocsc())
    m=np.zeros(n*n)
    m[ok]=lu.solve(np.ones(ok.size))
    eg=np.zeros(n*n)
    eg[diag]=g
    eg[ok]=lu.solve(-A[ok][:,diag]@g)
    np.testing.assert_allclose(eg-G.ravel(),2*m,atol=3.e-5,rtol=2.e-6)
    M=m.max()
    time=p@m.reshape(n,n)@p
    np.testing.assert_allclose(p@eg.reshape(n,n)@p,2*time,rtol=1.e-6)
    # Pairwise variation threshold by matrix spectral calculus.
    root=np.sqrt(p)
    lam,U=eigh(-Q*root[:,None]/root[None,:])
    lam[0]=0
    def tv(t):
        P=((U*np.exp(-lam*t))@U.T)*root[None,:]/root[:,None]
        return .5*pdist(P,metric='cityblock').max()-math.exp(-1)
    tau=brentq(tv,0,3*M)
    assert tau <= math.e*M*(1+1.e-6)
    H0=1/(p@(1/g))
    H=1/(p@(1/np.maximum(tau,g)))
    print(f"{label:23} {n:4} {M:13.6g} {tau:11.5g} {H0/M:9.5f} {H/M:9.5f}")
    return M,H0, H

def weighted(k,J):
    # Full binary tree with k leaves, labels 0...2k-2.
    edges=[(i,(i-1)//2,k*k) for i in range(1,2*k-1)]
    masses=[k]+[1]*(2*k-2)
    for leaf in range(k-1,2*k-1):
        parent=leaf
        for j in range(1,J+1):
            edges.append((parent,len(masses),2.**(-j)))
            parent=len(masses)
            masses.append(2**j)
    return graph(edges,masses)

def symmetric(a,odd=False):
    edges=[(0,j,a**4) for j in range(1,a+1)]
    v=a+1
    for j in range(int(math.log2(a))+1):
        s=2**j
        w=min(s,a/s)
        k=math.ceil(a*w**(1/3))
        u=math.ceil(s/math.sqrt(w))
        for _ in range(k):
            edges.append((0,v,a/s))
            for z in range(1,u):edges.append((v,v+z,a/s))
            v+=u
    sizes=np.full(v,2 if odd else 1)
    if odd:sizes[0]=3
    return graph(edges,sizes),sizes

def lift(Q,sizes,M):
    h=np.repeat(np.arange(len(sizes)),sizes)
    lam=max(2*np.max(-np.diag(Q)),1/M)
    A=np.zeros((len(h),len(h)))
    for i,x in enumerate(h):
        for j,y in enumerate(h):
            if x!=y:A[i,j]=Q[x,y]/(lam*sizes[y])
            elif i!=j:A[i,j]=(1+Q[x,x]/lam)/(sizes[x]-1)
    np.testing.assert_allclose(A,A.T)
    np.testing.assert_allclose(A.sum(axis=1),1)
    return lam,A-np.eye(len(h)),np.full(len(h),1/len(h))

def tree(h,k,r,l):
    edges=[(0,i) for i in range(1,h+1)]
    v=h+1
    for i in range(h+k):
        root=1+i%h
        for _ in range(l if i<h else r):
            edges.append((root,v))
            root=v
            v+=1
    return graph(edges)

def cubic(lengths,odd=False):
    edges=list(combinations(range(4),2))
    ports=edges[:len(lengths)]
    edges=edges[len(lengths):]
    v=4
    for (x,y),l in zip(ports,lengths):
        edges.extend([(x,v),(y,v)])
        anchor=v
        v+=1
        for _ in range(l):
            edges.append((anchor,v))
            edges.extend(e for e in combinations(range(v,v+4),2) if e!=(v,v+1))
            anchor=v+1
            v+=4
        edges.extend([(anchor,v+4),(v,v+4),(v+1,v+4)])
        edges.extend(e for e in combinations(range(v,v+4),2) if e!=(v,v+1))
        v+=5
    if odd:
        if odd == 'bridge':
            # First arm in the K4 example. Vertex 4 is the first port.
            edges.remove((4,5))
            a,b=4,5
        else:
            # Also exercise a subdivision inside a diamond.
            a,b=edges.pop(-10)
        edges.extend([(a,v),(b,v)])
    Q,p=graph(edges)
    if not odd:np.testing.assert_allclose(p,1/len(p))
    return Q,p

def regular(d,m,lengths):
    """Finite version of the two-edge cut calculation in Section 8.2."""
    assert m>d and (m*d)%2==0 and 2*len(lengths)<=m
    edges = [e for e in combinations(range(m),2)
             if min(e[1]-e[0],m+e[0]-e[1])<=d//2
             or (d%2 and e[1]-e[0]==m//2)]
    cuts=[]
    v=m
    for i, size in enumerate(lengths):
        u,w=2*i,2*i+1
        edges.remove((u,w))
        end = v+(d+1)*size
        for j in range(size):
            missing = {(v,v+1)}
            if j+1<size:
                missing.add((v+2,v+3))
            edges.extend(e for e in combinations(range(v,v+d+1),2)
                         if e not in missing)
            edges.extend([(u,v),(w,v+1)])
            cuts.append((v,end,[(v,u),(v+1,w)]))
            u,w=v+2,v+3
            v+=d+1

    Q,p = graph(edges)
    n=len(p)
    assert n==v and 2*len(edges)==n*d
    np.testing.assert_allclose(p, np.full(n,1/n))
    P=np.broadcast_to(p,(n,n))
    G=(np.linalg.inv(P-Q)-P)/p
    D=n*d
    energy=np.zeros(n)
    for u,w in edges:
        energy+=(G[u]-G[w])**2/D
    np.testing.assert_allclose(energy,np.diag(G),atol=1.e-9)
    lower=np.zeros(n)
    for v,end,crossing in cuts:
        current=sum((G[u]-G[w])/D for u,w in crossing)
        target=np.full(n,-(end-v)/n)
        target[v:end]+=1
        np.testing.assert_allclose(current,target,atol=1.e-9)
        lower+=D*target**2/2
    assert np.min(np.diag(G)-lower)>-1.e-9
    return Q,p

def check_scales(logN,d,delta):
    N=2.**logN
    b=math.log(N)
    vals=[(N*N*d)**.25,(N*delta)**(1/3),(N*d)**.5/b**.75,(N*d*delta)**(1/3)/b,N**.6]
    J=int(math.log2(min(vals)/10))
    s=2.**J
    q=min(d,max(b**3,s**4/N**2))
    P=max(q,b**3)
    D=N*q
    r=D/(s*P)
    a=r/s
    h=r*P
    g=s/a
    m=a*a*P
    T=m*s**2
    assert min(m,r/P,N/(s*r),N/h)>1-1.e-8
    assert 1.e-6<g<=1.00001*delta/1000
    start=max(0,math.ceil(-math.log2(a)))
    assert start<=J
    z=[]
    for first,last in [(0,start-1),(start,J)]:
        for j in range(first,last+1):
            z.append(2.**min((j-first)//3,(last-j)//3,int(math.log2(b*b))))
    assert sum(1/math.sqrt(x) for x in z)<45
    assert sum(z)<3*b**3
    assert sum((2.**j/s)*x for j,x in enumerate(z))<4
    times=[]
    order=0
    volume=0
    harm=h/(D*T)
    for j,x in enumerate(z):
        u=2.**j
        t=m*u*u/x**1.5
        times.append(t)
        if j<start:
            k=math.ceil(s*x/(a*u))
            v=math.ceil(t)
            assert v<=P+1
            ell=1
            order+=k*v
        else:
            k=s*x
            ell=math.ceil(a*u)
            v=a*u*P/x**1.5
            assert v>=1-1.e-8
            order+=k*(ell+v/q+math.sqrt(v))
            costs=sum(math.ceil(a*2.**i)*2**(1+(j-i)/3) for i in range(start,j+1))/(s*x)
            assert h*costs<12*m*u/x
        volume+=k*v
        harm+=k*(1+v/ell)/(D*D)
        assert .99<h*u/math.sqrt(x)/(k*v)*4.01 and k*v>=.999*h*u/math.sqrt(x)
        assert 1.+h/(k if j<start else s)<=3*m*u/x
    assert max(np.diff(np.log2(times)),default=0)<=3.50001
    assert min(np.diff(np.log2(times)),default=0)>=.49999
    assert order<12*N and volume<9*D
    assert harm*s*T<100
    return int(np.argmin(vals)),bool(start)

if __name__=="__main__":
    print(f"{'Example':23} {'n':>4} {'M':>13} {'tau':>11} {'H0/M':>9} {'H/M':>9}")
    for n in [2,3,7,13]:
        Q,p=graph(list(combinations(range(n),2)))
        M,H0,H=verify('complete graph',Q,p)
        np.testing.assert_allclose([M,H0],[(n-1)/2,(n-1)**2/n])
    for k,j in [(2,3),(4,4),(8,5)]:
        verify(f'weighted k={k} J={j}',*weighted(k,j))
    for a in [2,4,8]:
        verify(f'symmetric a={a}',*symmetric(a)[0])
    for a in [2,4]:
        (Q,p),sz=symmetric(a,True)
        M,H0,_=verify(f'prelift a={a}',Q,p)
        lam,B,mu=lift(Q,sz,M)
        M2,H2,_=verify(f'symmetric lift a={a}',B,mu)
        assert M2<=4*(lam*M+.5) and H2>=lam*H0*(1-1.e-6)
    for args in [(3,6,2,4),(5,11,3,6)]:
        verify('two-length tree',*tree(*args))
    for odd in [False,True]:
        verify('cubic, odd='+str(odd),*cubic([1,1,2,3],odd))
    verify('subdivided bridge',*cubic([1,1,2,3],'bridge'))
    for degree in range(3,9):
        for size in (degree+1,degree+1+(2 if degree%2 else 1)):
            label=f'regular d={degree}, core={size}'
            verify(label,*regular(degree,size,[1,3]))
    seen=set()
    count=0
    for logN in [56,72,100,132,180,228,270,314]:
        N=2.**logN
        vals=sorted(set([3,5,100,math.log(N)**3,N**.1,N**.33,N**.5,N**.51,N**.71,N**.85,N]))
        for i,d in enumerate(vals):
            for delta in vals[i:]:
                count+=1
                seen.add(check_scales(logN,d,delta))
    assert {i for i,_ in seen}==set(range(5))
    print("All identities pass. Budget checks:", count, "including all five active minima.")
