#!/usr/bin/env python3
"""Finite diagnostics and exact certificates for binary.tex and repetition.tex."""
from fractions import Fraction as Q
import itertools as it
import math
import numpy as np

if not __debug__:
    raise SystemExit('Run with assertions enabled.')
seed=292612
rng=np.random.default_rng(seed)
def close(a,b,tol=3e-8):
    np.testing.assert_allclose(a,b,rtol=tol,atol=tol)

def adj(a):
    return a.conj().T

def rand(m,n):
    return rng.normal(size=(m,n))+1j*rng.normal(size=(m,n))

def matpow(A,t):
    v,U=np.linalg.eigh((A+adj(A))/2)
    assert np.min(v)>-1e-10
    w=np.zeros_like(v)
    keep=v>1e-12
    w[keep]=v[keep]**t
    return (U*w)@adj(U)

def effect(A):
    close(A,adj(A))
    eig=np.linalg.eigvalsh(A)
    assert eig.min()>-1e-9 and eig.max()<1+1e-9

def proj(d):
    k=int(rng.integers(0,d+1))
    u=np.linalg.qr(rand(d,d))[0][:,:k]
    return u@adj(u)

def outer(a):
    return a@adj(a)

def state(d):
    a=outer(rand(d,d))+0.15*np.eye(d)
    return a/np.trace(a)

X=np.array([[0,1],[1,0]])
pauli=[np.eye(2),X,np.array([[0,-1j],[1j,0]]),np.diag([1,-1])]
weights=np.array([3,2,3,3])/11
e=48/55

def environments():
    # Build the Choi matrix independently from the Pauli Kraus representation.
    J=sum(p*outer(M.T.reshape(4,1)) for M,p in zip(pauli,weights))
    H0=2*J.T-np.eye(4)
    close(np.linalg.norm(H0,ord=2),3/11)
    close(np.trace(H0.reshape(2,2,2,2),axis1=1,axis2=3),np.zeros((2,2)))
    n=0
    for d in [1,2,3,5,8]:
        H=np.kron(H0,np.eye(d))
        I=np.eye(4*d)
        W=matpow(I+H,-.5)
        root=matpow(I+H,.5)
        def inflate(A):
            return np.kron(A,np.eye(2)).reshape(2,d,2,2,d,2).transpose(0,2,1,3,5,4).reshape(4*d,4*d)
        for _ in range(50):
            P0=proj(2*d)
            F0=np.kron(np.eye(2),proj(d))
            P,F=inflate(P0),inflate(F0)
            def C(P,F):
                return e*P+(1-e)*F+F@H@F+(P-F)@H@(I-2*F)@(P-F)
            A=C(P,F)
            close(A+C(I-P,I-F),I+H)
            close(A,e*P+(1-e)*F+P@H@(I-2*F)@P+P@H@F+F@H@P)
            T=W@A@W
            effect(T)
            pull=np.trace((root@T@root).reshape(2,2,d,2,2,d),axis1=1,axis2=4).reshape(2*d,2*d)/2
            close(pull,e*P0+(1-e)*F0)
            n+=1
    print(n,"environmental joint effect pullbacks, complements and positivity checks")

def divergences():
    def outputs(A,d):
        memory=np.trace(A.reshape(2,d,2,d),axis1=0,axis2=2)
        S=np.zeros((3*d,3*d),complex)
        S[:2*d,:2*d]=(1-e)*A
        S[2*d:,2*d:]=e*memory
        T=sum(w*np.kron(P,np.eye(d))@A@np.kron(P,np.eye(d)) for P,w in zip(pauli,weights))
        return S,T
    def Qs(A,B,t):
        C=matpow(B,(1-t)/(2*t))
        return np.trace(matpow(C@A@C,t)).real
    def Qp(A,B,t):
        return np.trace(matpow(A,t)@matpow(B,1-t)).real
    n=m=0
    for d in [1,2,3,5]:
        for _ in range(25):
            A,B=state(2*d),state(2*d)
            S,T=outputs(A,d)
            U,V=outputs(B,d)
            for t in [.5,.55,.75,.9,1.1,1.5,2.,3.,5.]:
                assert (Qs(S,U,t)-Qs(T,V,t))/(t-1)>-2e-7
                n+=1
            for t in [.1,.4,.7,1.2,1.8,2.]:
                assert (Qp(S,U,t)-Qp(T,V,t))/(t-1)>-2e-7
                m+=1
            # Verify the rectangular purification identity without sharing a matrix square root.
            b=rand(d+3,d+5); a=rand(d+3,d+4)
            a/=np.linalg.norm(a); b/=np.linalg.norm(b)
            for t in [.5,.57,.72,.95]:
                p=2*t
                block=matpow(adj(b)@b,1/p-1)@(adj(b)@a)
                close(sum(np.linalg.svd(block,compute_uv=False)**p),Qs(outer(a),outer(b),t))
    print(n,"sandwiched and",m,"Petz comparisons, 400 rectangular purification identities")
    # Pure pair alone fails fidelity. Reverse complement alone fails at order 5/2.
    assert .5>.25
    assert (1.5**2.5+.5**2.5)/2>.75+2**1.5/4

def strengths():
    def t(z):
        return math.sqrt(1-z*z)
    def g(c,h):
        return t(c)-h if h<=math.sqrt((1-c)/(1+c)) else (1-c)*(1/h-h)/2
    n=m=0
    for _ in range(6000):
        u,v,s=rng.random(3)
        if s*(1-v)<=1-u:
            continue
        d=1-u
        h=math.sqrt(d/(2*s-d))
        price=(s*t(v)-math.sqrt(d*(2*s-d)))/2
        close((s*g(v,h)-g(u,h))/2,price)
        z=rng.random()
        assert (s*g(v,z)-g(u,z))/2<=price+1e-9
        if s*t(v)**2<=t(u)**2:
            assert price<=3/128+1e-10
            a=math.sqrt(1-s)
            delta=(1-a)*a*a/(4+3*a+math.sqrt(16+24*a))
            assert (s*g(v,z)-g(u,z))/(3+z)<=delta+1e-9
            m+=1
        n+=1
    assert ((1-Q(5,8))*(Q(3,2)-1)**2/4)==Q(3,128)
    close((33-7*math.sqrt(21))/72,.012805140768)
    print(n,"bounded-payoff optima,",m,"comparisons under binary dominance")
    # A discretized independent check of the higher survival geometry.
    for _ in range(120):
        u,v,q=rng.random(3)
        a=t(v); b=max(q-1+v,0); L=math.hypot(a,b)
        expected=L-q if a/L<=t(u) else math.hypot(a-q*t(u),max(b-q*u,0))
        X=np.linspace(0,q*t(u),1501)
        Y=np.sqrt(np.maximum(0,q*q-X*X))
        computed=np.min(np.hypot(a-X,np.maximum(b-Y,0)))
        assert -1e-10<computed-expected<.002
    print("120 clipped disk distances checked by a separate grid")

def tv(n,p=Q(2,11),q=Q(12,55)):
    base=math.lcm(p.denominator,q.denominator)
    u,v=int(p*base),int(q*base)
    den=base**n
    pos=neg=0
    prev=1
    k=-1
    A=(base-u)**n
    B=(base-v)**n
    for j in range(n+1):
        diff=A-B
        if diff>0:
            assert prev==1
            pos+=diff
            k=j
        elif diff<0:
            neg-=diff
            prev=-1
        if j==n: break
        A,ra=divmod(A*u*(n-j),(base-u)*(j+1))
        B,rb=divmod(B*v*(n-j),(base-v)*(j+1))
        assert ra==rb==0
    assert pos==neg
    return Q(pos,den),k

def binomial():
    for n in [1,100,500,1000,3203,3204,4000]:
        x,k=tv(n)
        if n==1: assert x==Q(2,55)
        if n==3203: assert Q(98999480,10**8)<x<Q(98999481,10**8)<Q(99,100)
        if n==3204: assert Q(99,100)<Q(99001014,10**8)<x<Q(99001015,10**8)
        print(n,k,format(float(x),'.12f'))
    for n in range(1,10):
        # Exhaust the count of erasures and their independent Bell labels.
        for j in range(n+1):
            right=Q(math.comb(n,j)*12**j*43**(n-j),55**n)
            left=sum(math.comb(n,k)*Q(48,55)**k*Q(7,55)**(n-k)*
                   math.comb(k,j)*Q(1,4)**j*Q(3,4)**(k-j) for k in range(j,n+1))
            assert left==right
    # Second proof for both threshold lengths, using direct integer binomial coefficients.
    for n in [3203,3204]:
        term=lambda j:10**j*45**(n-j)-12**j*43**(n-j)
        assert term(639)>0>term(640)
        direct=sum(math.comb(n,j)*term(j) for j in range(640))
        assert Q(direct,55**n)==tv(n)[0]
    print("Exact binomial cutoff bracket and independent threshold sums passed")
    # At a=3/5, b^2=(2/5)(38/25+4 sqrt(34)/25).
    upper=Q(9906,10000)
    assert Q(5831,1000)**2>34
    assert Q(2,5)*(Q(38,25)+Q(4,25)*Q(5831,1000))<upper**2
    assert upper**500<Q(1,100)
    print("Pure-to-erasure 500-use certificate passed")

def recovery():
    # The polar inverse makes an explicit exact Kraus component.
    n=0
    for d in (2,3,5):
        for _ in range(36):
            B=rand(2*d,d)
            K=np.linalg.qr(B)[0].reshape(2,d,d)
            coef=rng.normal(size=2)+1j*rng.normal(size=2)
            coef/=np.linalg.norm(coef)
            A=coef[0]*K[0]+coef[1]*K[1]
            t=np.linalg.svd(A,compute_uv=False).min()
            L=t*np.linalg.inv(A)
            effect(adj(L)@L)
            close(L@A,t*np.eye(d))
            cp=sum(outer((L@a).reshape(-1,1)) for a in K)-t*t*outer(np.eye(d).reshape(-1,1))
            assert np.linalg.eigvalsh(cp).min()>-1e-8
            n+=1
    print(n,"inverse filter and completely positive component tests")
    for j in range(1,100):
        z=math.pi*j/400
        v=math.sin(2*z)
        a=math.cos(z)/(math.cos(z)+math.sin(z))
        weight=1/(math.cos(z)**2/a+math.sin(z)**2/(1-a))
        close(weight,1/(1+v))
        assert weight<1-v/2
    print("99 rotated-basis negative controls")

def rates():
    # Binary prior on states, classical target. Check the tangent optimum
    # against random global measurements up to four copies.
    n=0
    a=.6
    sqrt=math.sqrt
    A=(1+a)/2; B=(1-a)/2; s=1-a*a
    states=[outer(np.array([[sqrt(A)],[sign*sqrt(B)]])) for sign in [1,-1]]
    law=np.array([[s,0,a*a],[0,s,a*a]])
    w=a*a*(1+a)/(1+a*a)
    C=(sqrt(A-w)+sqrt(B))**2/2
    b=(sqrt(1+a)/2)*(sqrt(1+a*a)+1-a)
    close(b,sqrt(s*C)+a*sqrt(w))
    # Direct dual check. The single-copy weights are half the square roots of likelihood ratios.
    W=[.5*sqrt(s/C)*z for z in states]+[.5*a/sqrt(w)*sum(states)]
    pivot=W[2][0,0]
    dual=np.diag([pivot,b-pivot])
    for v in W: assert np.linalg.eigvalsh(dual-v).min()>=-1e-10
    for k in range(1,5):
        rho=states
        P=law
        Y=dual
        for _ in range(1,k):
            rho=[np.kron(z,v) for z,v in it.product(rho,states)]
            P=np.kron(P,law)
            Y=np.kron(Y,dual)
        for word in it.product(W,repeat=k):
            R=word[0]
            for z in word[1:]:
                R=np.kron(R,z)
            assert np.linalg.eigvalsh(Y-R).min()>-1e-10
        for _ in range(10):
            U=np.linalg.qr(rand(3**k,2**k))[0]
            R=np.array([np.diag(U@z@adj(U)).real for z in rho])
            assert (np.sqrt(np.maximum(P*R,0)).sum()/len(rho))<b**k+1e-9
            n+=1
    print("120 tensorized positive-score dual inequalities and",n,"joint POVM checks")
    # Explicit distinction between a mixture and one fixed response.
    grid=np.linspace(.5,.999999,1001)[None,:]
    t=np.linspace(.00001,.99999,600)[:,None]
    F=np.minimum(grid**(1-t),.5**t*(grid**(1-t)+(1-grid)**(1-t)))
    assert np.min(np.max(F,axis=1))>.918
    assert np.max(np.min(F,axis=0))<.898
    print("Classical minimax order gap on 600600 grid points")
    for m in [2,3,4,8,18]:
        g=np.linspace(1/m,1.,101)
        f=g*g+(1-g)**2/(m-1)
        assert np.all((g-f)/g<=(math.sqrt(m)-1)/(math.sqrt(m)+1)+1e-10)
    print("505 normalized witness bounds")

def block_exact():
    # Theorem paramlimit. Equalities are tested entirely with rational arithmetic.
    count=0
    for D in range(2,202):
        for j in range(1,51):
            a=Q(j,50*(D-1)); k=(D-1)*a
            g=1-k; L=g+a
            e=(1+a)*g/(g+2*a)
            r=1-e
            assert e==1-a-2*(D-2)*a*a/(g+2*a)
            assert r==a*(1+k)/(g+2*a)
            assert (e-g)/D==((D-2)*a*g)/(D*(g+2*a))
            assert r>=a and e>=g
            if D>2:
                eps=Q(1,100)
                upper=1-a+2*a*eps-2*(D-2)*a*a*(1-eps)/(g+2*a)
                assert upper>e
            if (2*D-5)*a<=1:
                c=e/max(k,L)
                assert e>=c*k and e>=c*a
                for u in (-k,a):
                    det=(e-c*u)*(r+(1-c)*u)-c*c*u*u
                    assert det==e*r+(e-c)*u-c*u*u and det>=0
                    assert r+(1-c)*u>=0
                count+=1
    print("10000 exact block thresholds and",count,"pairs of complementary determinants")
    assert 1-4*Q(1,10) < 1-2*Q(1,10) < Q(33,40)
    for D,a,N,lo,hi in [(4,Q(1,6),1344,989986,990004),(6,Q(1,7),752,989986,990006)]:
        p=(1-(D-1)*a)/D
        q=p*(1+a)/(1-(D-3)*a)
        assert (2*D-5)*a<=1
        for n,bound in ((N-1,lo),(N,hi)):
            value,last=tv(n,p,q)
            assert Q(bound,10**6)<value<Q(bound+1,10**6)
            direct=sum(math.comb(n,i)*(p**i*(1-p)**(n-i)-q**i*(1-q)**(n-i))
                       for i in range(last+1))
            assert direct==value and (value>Q(99,100))==(n==N)
            print("D",D,"n",n,"last positive index",last,"TV",format(float(value),'.12f'))
    # The adjoint of the hit effect averaged over blocks is I/D at erasure.
    for sizes in [(2,1),(3,2),(4,1,1),(1,)*6,(2,2,1)]:
        D=sum(x*x for x in sizes)
        for d in sizes:
            assert Q(d*d,D)*Q(1,d*d)==Q(1,D)
    # The cited channel path uses ordered compositions, all three choices admit the reverse bound.
    for D,a in [(4,Q(1,11)), (4,Q(1,6)), (3,Q(1,4)),(9,Q(1,48)), (6,Q(1,7))]:
        r=a*(1+(D-1)*a)/(1-(D-3)*a)
        assert (2*D-5)*a<=1
        if D==9: assert r*(2*a-r)/6==Q(1,15552)
        if D==4: assert (2*a-r)/9 in [Q(1,165),Q(1,270)]
        if D==3: assert (2*a-r)/6==Q(1,48)
        if D==6: assert (5*a-r)/30==Q(1,105)

def block_frames():
    # Complex phases with sum of weighted diagonals zero. Frame probabilities are
    # computed independently for unequal weights and non-diagonal memory effects.
    roots=lambda n:np.exp(2j*np.pi*np.arange(n)/n)
    data=[[(1,[w]) for w in roots(3)],
          [(2,[1,-1])],
          [(2,np.exp(1j*np.array([1.,-1.])*math.acos(-.25))),(1,[1])],
          [(2,[1,-1]),(3,roots(3))],
          [(2,[1,-1]),(1,[1j]),(1,[-1j])],
          [(1,[w]) for w in roots(6)]]
    checked=0
    for pairs in data:
        D=sum(d*d for d,_ in pairs); B=D-2; m=2+2*B
        def center(sign):
            C=[]; rows=[]
            for d,angles in pairs:
                cols=np.array([np.kron(np.eye(d)[i],np.array([1,sign*w])/math.sqrt(2))
                               for i,w in enumerate(angles)]).T
                C.append(cols)
                rows.append(cols.reshape(d,2,d).transpose(1,0,2).reshape(2,d*d)*math.sqrt(2*d/D))
            R=np.hstack(rows)
            close(R@adj(R),np.eye(2))
            rest=np.linalg.svd(R,full_matrices=True)[2][2:]
            close(R@adj(rest),np.zeros((2,B)))
            W=[]; offset=0
            for d,_ in pairs:
                v=rest[:,offset:offset+d*d]*math.sqrt(D/(B*d))
                offset+=d*d
                X=v.reshape(B,d,d).transpose(1,0,2).reshape(d*B,d)
                close(adj(X)@X,np.eye(d))
                W.append(X)
            return C,W
        C,L=center(1); Cp,K=center(-1)
        def place(X,d,start):
            R=np.zeros((d,m,d),complex)
            R[:,start:start+X.shape[0]//d,:]=X.reshape(d,-1,d)
            return R.reshape(d*m,d)
        for eps in [.002,.12,.49,.95]:
            E=[]; A=np.zeros((m,m),complex)
            for i,(d,_) in enumerate(pairs):
                v=place(C[i],d,0); u=place(Cp[i],d,0)
                l=place(L[i],d,2); k=place(K[i],d,2+B)
                P=outer(math.sqrt(1-eps)*v+math.sqrt(eps)*l)+outer(-math.sqrt(eps)*u+math.sqrt(1-eps)*k)
                P+=np.kron(np.eye(d),np.diag([0]*(2+B)+[1]*B))-outer(k)
                close(P@P,P)
                A+=np.trace(P.reshape(d,m,d,m),axis1=0,axis2=2)*d/D
                E.append((d,P,v,u,l,k))
            close(A,np.diag([.5]*2+[eps/B]*B+[1-eps/B]*B))
            a=.68/(D-1)
            e=(1+a)*(1-(D-1)*a)/(1-(D-3)*a)
            f=proj(m)
            for flip in [False,True]:
                avg=np.zeros((2,2),complex)
                F=np.eye(m)-f if flip else f
                for d,P,v,u,l,k in E:
                    G=(1+a)*np.kron(np.eye(d),A)-a*P
                    if flip: G=np.eye(d*m)-G
                    G-=e*np.kron(np.eye(d),F)
                    for i in range(d):
                        Z=np.column_stack([u[:,i],k[:,i]]) if flip else np.column_stack([v[:,i],l[:,i]])
                        avg+=d/D*adj(Z)@G@Z
                t=np.trace(F[:2,:2])/2
                idx=2+B if flip else 2
                z=np.trace(F[idx:idx+B,idx:idx+B])/B
                cross=-a*math.sqrt(eps*(1-eps))
                close(avg,np.array([[(1-a)/2+a*eps-e*t,cross],
                                    [cross,eps*(1-(D-3)*a)/B-e*z]]))
                checked+=1
    print(checked,"averaged necessity compressions, including unequal quantum blocks")

def block_environment():
    attempts=0
    for ds in [[1,1],[1,1,1],[2,1],[2],[3],[1]*6,[1,2,1],[2,3]]:
        D=sum(x*x for x in ds); h=sum(ds)
        sigma=np.concatenate([np.full(x,x/D) for x in ds])
        idx=0; masks=[]; zero=np.zeros((h*h,h*h))
        for d in ds:
            v=np.zeros(h)
            v[idx:idx+d]=1
            mask=np.diag(v); masks.append(mask); idx+=d
            zero+=D/d*outer(mask.reshape(-1,1))
        for t in [.3,.97,1.]:
            a=t/max(D-1,2*D-5)
            k=(D-1)*a
            e=(1+a)*(1-k)/(1-k+2*a)
            c=e/max(k,1-k+a)
            if abs(e)<1e-10: continue
            d=2; I=np.eye(h*h*d)
            H=np.kron(a*(np.eye(h*h)-zero),np.eye(d))
            def inflate(A):
                return np.kron(A,np.eye(h)).reshape(h,d,h,h,d,h).transpose(0,2,1,3,5,4).reshape(I.shape)
            # Weighted expectation, with the input and memory on the outer legs.
            def avg(C):
                return np.einsum(
                    'anibnj,n->aibj',C.reshape(h,h,d,h,h,d),sigma).reshape(h*d,h*d)
            close(avg(H),np.zeros((h*d,h*d)))
            W=matpow(I+H,-.5)
            for _ in range(5):
                P0=proj(h*d); F0=sum(np.kron(m,proj(d)) for m in masks)
                P=inflate(P0); F=inflate(F0)
                close(H@F,F@H)
                def lift(P,F):
                    return e*P+(1-e)*F+F@H@F+c*(P-F)@H@(I-2*F)@(P-F)
                C=lift(P,F)
                close(C+lift(I-P,I-F),I+H)
                effect(W@C@W)
                close(avg(C),e*P0+(1-e)*F0)
                attempts+=1
    print(attempts,"weighted complementary lifts including the determinant boundary")

def error_bases():
    # Exhaust the remaining words in the NP test for arbitrary small Pauli laws.
    n_tests=0
    for weights,e in [([0,2,2,3],.72),([3,5,7,10],.97),([2,4,8,1],.2),
                      ([9,3,3,1],.5),([0,1,1,1],.6),([9,0,0,0],.4)]:
        P=np.array(weights,dtype=float); P/=P.sum()
        b=e/len(P)
        low,high=0.,1.
        for _ in range(61):
            mid=(low+high)/2
            if np.maximum(b,P*mid).sum()<=1: low=mid
            else: high=mid
        T=np.maximum(b,P*low)
        close(T.sum(),1)
        ratio=P/T
        close(ratio[T>b+1.e-10],ratio.max())
        for n in range(1,5):
            # Optimal acceptance over the surviving labels conditioned on erased values.
            accept=0.
            for k in range(n+1):
                best=sum(math.prod(ratio[i] for i in seq)*ratio.max()**(n-k)>=1-1.e-10
                         for seq in it.product(range(len(P)),repeat=k))/len(P)**k
                accept+=math.comb(n,k)*e**k*(1-e)**(n-k)*best
            PP=TT=np.array([1.])
            for _ in range(n):
                PP=np.kron(PP,P); TT=np.kron(TT,T)
            close(PP[PP>=TT-1e-12].sum()-accept,.5*abs(PP-TT).sum())
            n_tests+=1
    print(n_tests,"orthogonal-unitary likelihood tests optimized over all surviving letters")

if __name__=="__main__":
    print('NumPy',np.__version__,'seed',seed)
    binomial()
    environments()
    divergences()
    strengths()
    rates()
    recovery()
    block_exact()
    block_frames()
    block_environment()
    error_bases()
    print("Finite diagnostics passed. Universal inequalities depend on the written proofs.")
