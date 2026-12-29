#!/usr/bin/env python3
"""Small, independent tests for the analytic and channel-order arguments."""
import itertools
from decimal import Decimal as D, localcontext
from fractions import Fraction as Q
import math
import numpy as np

if not __debug__:
    raise SystemExit('Run with assertions enabled.')
seed = 20261229
rng = np.random.default_rng(seed)
eye, kron = np.eye, np.kron

def close(x,y,tol=2e-9):
    np.testing.assert_allclose(x,y,atol=tol,rtol=tol)

def adj(x):
    return x.conj().T

def rand(n,m=None):
    if m is None:
        m=n
    return rng.normal(size=(n,m))+1j*rng.normal(size=(n,m))

def unit(n):
    return np.linalg.qr(rand(n))[0]

def pos(x):
    close(x,adj(x))
    assert np.linalg.eigvalsh(x).min()>=-2e-9

def white(n):
    return eye(n)/n

def projector(x):
    return np.outer(x,x.conj())

def density(n):
    x=rand(n)
    x=x@adj(x)
    return x/np.trace(x)

def pt(x,b):
    a=x.shape[0]//b
    return x.reshape(a,b,a,b).transpose(0,3,2,1).reshape(a*b,a*b)

def entropy(p):
    p=np.asarray(p,dtype=float)
    p=p[p>0]
    return -np.dot(p,np.log(p))

def spectral():
    # Reciprocal multiplier and derivative as identities of rational functions.
    count=0
    with localcontext() as ctx:
        ctx.prec=96
        for num in range(1,51):
            for den in range(1,41):
                z=Q(num,den)
                b=lambda z:(2*z*z+z)/(z*z+z+1)
                assert b(z)+b(1/z)==2
                n=(z-1)*(4*z*z+z+1)
                d=2*z*(z*z+z+1)
                np1=4*z*z+z+1+(z-1)*(8*z+1)
                dp=6*z*z+4*z+2
                assert 1/z-(np1*d-n*dp)/d**2==(z-1)**3*(2*z+1)*(z+1)/(2*z**2*(z*z+z+1)**2)
                # Constant term in the entropy inequality (the log terms match).
                assert 1-z*z-(1+b(z))*(z-1)**2 == -2*z*z*n/d
                zz=D(num)/D(den)
                assert zz.ln()>=(zz-1)*(4*zz*zz+zz+1)/(2*zz*(zz*zz+zz+1))
                count+=1
    print(count,'exact reciprocal and derivative identities, with 96-digit scalar tests')
    for n in (3,6,9,12):
        for j in range(30):
            M=density(n)
            M=M/math.sqrt(np.trace(M@M).real)
            ds=rng.uniform(.05,1,n)
            ds/=np.linalg.norm(ds)
            a,U=np.linalg.eigh(M)
            E=M-np.diag(ds)
            z=a[:,None]/ds[None,:]
            b=(2*z*z+z)/(z*z+z+1)
            Delta=np.sum(a*a*np.log(a*a))-np.diag(M@M).real@np.log(ds*ds)
            assert Delta+2e-9>=np.sum(np.abs(E)**2)+np.sum(b*np.abs(adj(U)@E)**2)
            X=density(n); L=density(n)+.05*eye(n); C=density(n)
            left=np.trace(X@C@X@C).real
            right=np.trace(C@L@C@X@np.linalg.inv(L)@X).real
            assert left<=right+2e-10
    print('120 noncommuting spectral and Cauchy comparisons')

def strict():
    checked=0
    for m in list(range(2,34))+[70,101,500,1300]:
        smax=1/(m+1)
        for t in np.linspace(1,m,61):
            def f(a,s):
                return (1-a/m)/(1-s)+(a/m)/(1+(m-1)*s)
            if t<=4*m/(m+3):
                g=math.sqrt((m-1)*t/(m-t))
                s=(g-1)/(m-1+g)
                minimum=(math.sqrt((1-1/m)*(1-t/m))+math.sqrt(t)/m)**2
            else:
                s=smax
                minimum=(1+1/m)*(1-t/(2*m))
            close(f(t,s),minimum)
            assert -math.log(minimum)+1e-12>=math.log(t)**2/(4*(m-1))
            p=t*s/(1+(m-1)*s-t*s)
            assert -1e-10<=p<=1+1e-10
            a=np.linspace(1,m,47)
            assert np.max(f(a,s)*a**p)<=minimum*t**p+1e-9
            assert np.min(f(t,np.linspace(0,smax,77)))>=minimum-1e-12
            checked+=1
    print(checked,'optimized finite-dimensional strictness and tangent inequalities')

def exponents():
    checked=0
    for n,g,L in itertools.product(range(2,36),(1,3,11,101),(2,4,8,256,2**24)):
        v=Q(1,L)
        G=16*g/v+3+1/v
        margin=4*g/v
        assert (margin-1)*v/2>g and margin.denominator==1
        for m in range(n,5*n+1):
            a=m//n
            assert 2*a*n>m
            assert 2+m*margin-a*n*(G-1)<=-m*g
            checked+=1
    print(checked,'exact expurgation and decoding exponents (integer arithmetic)')

def minors():
    for k in range(300):
        X,Y=rand(4,3),rand(4,2)
        def pair(i,j):
            return np.outer(X[i],Y[j])-np.outer(X[j],Y[i])
        def val(i,j):
            return np.linalg.norm(pair(i,j))
        assert val(0,1)*val(2,3) <= 2*(val(0,2)*val(1,3)+val(0,3)*val(1,2))+1e-12
    # PPT control lift in order.tex. Alice indices (control, data); Bob likewise.
    coord=eye(4)
    swap=np.arange(16).reshape(4,4).T.ravel()
    sym=(eye(16)+eye(16)[swap])/2
    b01=kron(coord[0],coord[1])
    b23=(kron(coord[2],coord[3])-kron(coord[3],coord[2]))/math.sqrt(2)
    control=.45*sym/10+.55*projector(kron(coord[0],coord[0]))
    def split(vec):
        return vec.reshape(4,4,2,2).transpose(0,2,1,3).reshape(-1)
    tau=kron(control,white(4)).reshape(4,4,2,2,4,4,2,2).transpose(0,2,1,3,4,6,5,7).reshape(64,64)
    assert np.linalg.eigvalsh(pt(tau,8)).min()>0
    eps=.001
    for j in range(12):
        V=np.column_stack([split(kron(b01,kron(y,eye(2)[0])))+eps*split(kron(b23,kron(y,y))) for y in eye(2)])
        close(adj(V)@V,eye(2)*(1+eps*eps))
        state=(tau+eps*V@density(2)@adj(V))/(1+eps*(1+eps*eps))
        pos(state);pos(pt(state,8));close(np.trace(state),1)
        v=unit(2)[:,0]
        M=(V@v).reshape(8,8)
        close(np.sort(np.linalg.svd(M,compute_uv=False)**2),
              np.sort(np.r_[1.,np.tile(np.abs(v)**2*eps**2/2,2),np.zeros(3)]))
    print('300 minor inequalities and 12 positive-partial-transpose control lifts')

def polygon():
    # A classical channel on the environment gives an exactly known guessing rule.
    checks=0
    for q in (2,3,4,5,8,11):
        a=np.arange(1,q+1)*np.pi/q
        def h(x):
            p=np.clip((1-x)/2,0,1)
            mask=(p>0)&(p<1)
            b=np.full(p.shape,np.log(2.))
            b[mask]+=p[mask]*np.log(p[mask])+(1-p[mask])*np.log1p(-p[mask])
            return b
        C=np.mean(h(np.cos(a-a[0])))
        grid=np.linspace(0,math.pi,601)
        assert np.max(h(np.cos(grid[:,None]-a)).mean(axis=1))<=C+1e-10
        for k in range(10):
            # Rows are posteriors given classical outputs of equal probability.
            post=rng.dirichlet(np.ones(q),size=9)
            selected=np.argmax(post,axis=1)
            axes=np.cos(a[selected][:,None]-a)
            pg=np.mean(post.max(axis=1))
            for t in (1e-4,1e-6,1e-8):
                R=np.mean(h(axes*((1-t)+t*post)))
                assert abs((C-R)-(1-pg)*t*math.log(1/t)/(2*q)) < 3*t
                checks+=1
    print(checks,'polygon entropy leading-term checks plus axis scans')

def weyl(b):
    for x in range(b):
        for y in range(b):
            Z=np.diag(np.exp(2j*np.pi*y*np.arange(b)/b))
            yield np.roll(eye(b),x,axis=0)@Z

def choi(kraus):
    return sum(projector(X.T.ravel()) for X in kraus)

def apply(kraus,ref,X):
    return sum(kron(K,eye(ref))@X@adj(kron(K,eye(ref))) for K in kraus)

def isometry(a,b,f):
    return list(unit(b*f)[:,:a].reshape(f,b,a))

def guessing():
    ct=0
    for a,b,y in ((2,2,2),(2,3,4),(3,2,3),(4,4,3)):
        for _ in range(12):
            T=isometry(a,y,2)
            Psi=isometry(y,b,2)
            H=density(a*b)
            bell=projector(eye(b).ravel())/b
            P=apply([adj(X) for X in Psi],b,bell)
            S=np.zeros((b*y,b*y),complex)
            g=0
            for V in weyl(b):
                L=kron(eye(y),V); R=kron(eye(a),V)
                E=L@P@adj(L)
                S+=E
                g+=np.trace(E@apply(T,b,R@H.T@adj(R))).real/b**2
            close(S,eye(b*y))
            close(g,np.trace(H@choi([Y@X for X in T for Y in Psi]))/b)
            ct+=1
    print(ct,'Weyl orbit POVMs and Choi score equalities with full transpose')
    for b in (2,3,4,5):
        for _ in range(7):
            basis=unit(b)
            d=np.zeros((b,b),complex)
            density_sum=np.zeros((b*b,b*b),complex)
            states=[V.reshape(-1)/math.sqrt(b) for V in weyl(b)]
            close(np.array(states)@adj(np.array(states)),eye(b*b))
            for v in states:
                Y=adj(basis)@v.reshape(b,b)
                rho=projector(v)
                density_sum+=rho
                # Conditional states given the observed basis value on first register.
                for i in range(b):
                    close(np.linalg.norm(Y[i])**2,1/b)
                    d+=projector(Y[i])
            close(d,b*eye(b))
            close(density_sum,eye(b*b))
            # The measurement sums to identity, and dual identity/b dominates every
            # conditional prior times state. This checks optimality, not only feasibility.
            for i in range(b):
                rows=[(adj(basis)@v.reshape(b,b))[i] for v in states]
                close(sum(projector(x) for x in rows),eye(b))
                for x in rows:
                    pos(eye(b)/b-projector(x))
                close(sum(np.linalg.norm(x)**4 for x in rows)/b,1/b)
    print('28 Bell-label dephasing optima in independent random bases, dimensions 2 through 5')

def shield():
    # Reduced finite examples check the correction and transpose, not asymptotic hiding.
    d=2
    swap=np.arange(4).reshape(2,2).T.ravel()
    F=np.diag([1.,1.,1.,-1.])@eye(4)[swap]
    close(F@F,eye(4))
    T=np.diag([1.,0.,0.,1.])
    close(pt(F,2)@pt(F,2),2*T)
    checks=0
    for q in (2,3,4):
        # q=3,4 use a larger phase alphabet and just two different auxiliary words.
        for j in range(4):
            U=[unit(d*d) for i in range(q)]
            aux=[eye(4) if i%2==0 else F for i in range(q)]
            phase=[np.diag(np.exp(2j*np.pi*i*np.arange(q)/q)) for i in range(q)]
            def reorder(A,B,C):
                obj=kron(kron(A,B),C)
                return obj.reshape(d,d,2,2,q,d,d,2,2,q).transpose(0,2,1,3,4,5,7,6,8,9).reshape(16*q,16*q)
            D=16*q
            weights=rng.dirichlet(np.ones(q))
            S=np.vstack([math.sqrt(weights[i])*reorder(U[i],aux[i],phase[i]) for i in range(q)])
            state=S@adj(S)
            diag=kron(np.diag(weights),eye(D))
            X=state-diag
            B=np.zeros_like(X)
            for i,jj in itertools.combinations(range(q),2):
                C=np.linalg.norm(pt(U[i]@adj(U[jj]),d),ord=2)
                diff=(i-jj)%2!=0
                A=C*(math.sqrt(2) if diff else 1)*reorder(eye(4),T if diff else eye(4),eye(q))
                for h in (i,jj):
                    sl=slice(h*D,(h+1)*D)
                    B[sl,sl]+=A
            b=4*q
            lift=state+B+pt(X,b)
            close(pt(lift,b),lift)
            pos(state);pos(B+pt(X,b));pos(B-pt(X,b))
            tr_phase=np.trace(X.reshape(q*D//q,q,q*D//q,q),axis1=1,axis2=3)
            close(tr_phase,0)
            close(np.trace(lift),D+np.trace(B))
            checks+=1
    print(checks,'phase-tagged PPT corrections of both signs, trace and exact transpose identities')

if __name__=='__main__':
    print('NumPy',np.__version__,'seed',seed)
    spectral()
    strict()
    exponents()
    minors()
    polygon()
    guessing()
    shield()
    print('Finite checks passed. These tests are separate from the asymptotic proofs.')
