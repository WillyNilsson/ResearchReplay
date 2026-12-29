#!/usr/bin/env python3
"""Independent finite tests for binary.tex. No data downloads, no optimization packages."""
from fractions import Fraction as Q
import math
import numpy as np

if not __debug__:
    raise SystemExit('Run with assertions enabled.')
seed = 20261229
rng = np.random.default_rng(seed)
eye, kron = np.eye, np.kron

def close(x, y, tol=4e-9):
    np.testing.assert_allclose(x, y, rtol=tol, atol=tol)

def adj(x):
    return x.conj().T

def herm(x):
    return (x + adj(x)) / 2

def random(n):
    return rng.normal(size=(n,n)) + 1j*rng.normal(size=(n,n))

def unitary(n):
    return np.linalg.qr(random(n))[0]

def proj(n, rank=None):
    if rank is None:
        rank = rng.integers(n+1)
    v = unitary(n)[:,:rank]
    return v @ adj(v)

def eigen(x):
    close(x, adj(x))
    return np.linalg.eigvalsh(herm(x))

def pos(x, tol=4e-9):
    assert eigen(x).min() >= -tol

def effect(x):
    vals = eigen(x)
    assert vals.min() >= -4e-9 and vals.max() <= 1+4e-9

def norm1(x):
    return np.linalg.svd(x, compute_uv=False).sum()

def vec(v):
    return np.array([[1., v], [0., math.sqrt(1-v*v)]])

def outer(v):
    return np.outer(v,v.conj())

def pure_checks():
    # Projector test on the full signal-memory space, including noncommuting compressions.
    # Check via congruence in physical coordinates, not only the two block inequalities.
    count = 0
    for d in (1,2,3,5,8):
        for k in range(120):
            v,u = sorted(rng.uniform(0,.999,2))
            if k < 5:
                v,u = [(0,.25),(0,.5),(.6,.95),(.94,.999),(.995,.9955)][k]
            r=(1-u*u)/(1-v*v)
            e=1-r
            a,b=(kron(z[:,None],eye(d)) for z in vec(v).T)
            src=kron(vec(u),eye(d))
            T=proj(2*d)
            P=proj(d, (k % (d+1)))
            def K(P):
                return e*(a@P@adj(b)-b@P@adj(a))
            def gram(T,P):
                W=np.block([[v*eye(2*d)+K(eye(d)-2*P), math.sqrt(r/e)*K(P)@b],
                            [math.sqrt(r/e)*adj(a)@K(P), u*u*eye(d)]])/u
                pos(eye(3*d)-adj(W)@W)
                B1,B2=(np.hstack([math.sqrt(r)*adj(j)@T, math.sqrt(e)*P]) for j in (a,b))
                Z=B1@W@adj(B2)
                Q1,Q2=(r*adj(j)@T@j+e*P for j in (a,b))
                return np.block([[Q1,Z],[adj(Z),Q2]])
            G=gram(T,P)
            H=gram(eye(2*d)-T,eye(d)-P)
            pos(G); pos(H)
            close(G+H,adj(src)@src)
            inv=np.linalg.inv(src)
            pulled=adj(inv)@G@inv
            effect(pulled)
            for s,j in zip(vec(u).T,[a,b]):
                J=kron(s[:,None],eye(d))
                close(adj(J)@pulled@J,r*adj(j)@T@j+e*P)
            blocks=[herm(random(d)),herm(random(d))]
            def out(x):
                return sum(kron(outer(z),B) for z,B in zip(vec(x).T,blocks))
            assert norm1(out(u))+1e-8 >= r*norm1(out(v))+e*norm1(sum(blocks))
            count += 1
    print(count,'all-overlap completions, complementary blocks, full effects and trace-norm tests')

def flagged_ordinary():
    # Simulate arbitrary target measurements at the smaller source survival cutoff.
    count=0
    for n in (2,3,4,8,11):
        for k in range(80):
            u,v=sorted(rng.uniform(0,.999,2))
            if k == 0:
                u,v=0,.6
            r=math.sqrt((1-v*v)/(1-u*u))
            t=r*(1-u)/(1-v)
            W=unitary(n)[:,:2]
            p,q=(np.abs(W@z)**2 for z in vec(v).T)
            mu=(p+q)/2
            z=np.abs(p-q)/(2*mu)
            phi=1-np.sqrt(np.maximum(0,1-z*z))
            w=np.minimum(1,1/t+(t-1/t)*phi/2)
            assert np.min(w-z)>-1e-9 and mu@w<=r+1e-9
            assert np.max(w-np.sqrt(np.maximum(0,w*w-z*z))-t*phi)<1e-8
            w+=(1-w)*(r-mu@w)/(1-mu@w)
            common=mu*(1-w)
            close(common.sum(),1-r)
            p0,q0=[(a-common)/r for a in (p,q)]
            assert min(p0.min(),q0.min())>-1e-9
            f=np.sqrt(np.maximum(0,p0*q0)).sum()
            assert f>=u-1e-9
            # Reconstruct a physical POVM by matching both columns of the isometry.
            V=np.column_stack([kron(np.sqrt(np.maximum(p0,0)),np.array([1.,0.])),
                               kron(np.sqrt(np.maximum(q0,0)),vec(min(1,u/f))[:,1])])
            isometry=V@np.linalg.inv(vec(u))
            close(adj(isometry)@isometry,eye(2))
            for z,law in zip(vec(u).T,[p,q]):
                close(r*(np.abs(isometry@z)**2).reshape(n,2).sum(axis=1)+common,law)
            count+=1
    print(count,'ordinary measurement simulations at the sharp survival threshold')

def qutrit():
    # Reconstruct the decoder independently as maximum likelihood on the Bell labels.
    last=None
    for j in range(101):
        z=1-Q(j,10000)
        r=7/(7+48*z**11)
        p=[(1+z**12+2*z**10)/4,(1+z**12-2*z**10)/4,(1-z**12)/4,(1-z**12)/4]
        assert sum(p)==1 and min(p)>=0
        received=[[sum(p[t^i] for i in range(4) if i!=a)/3 for t in range(4)] for a in range(3)]
        win=(1-r)/3+r*sum(max(row[t] for row in received) for t in range(4))/3
        assert win==Q(1,3)+7*z**10*(3-z*z)/(18*(7+48*z**11))
        assert 7*(30-12*z*z)-48*(3*z**11+z**13)<=-Q(4224,100)
        assert last is None or win>last
        last=win
    for j in range(1001):
        x=Q(j,1000)
        y=lambda t:96*t*t/(11*(1+8*t))
        assert y(x)+y(1-x)>=Q(48,55)
    print('101 exact Bell decoder scores strictly increasing, 1001 rational margin tests')
    for d in (1,2,3,5,8):
        for k in range(56):
            p=proj(2*d)
            a=(p[:d,:d]+p[d:,d:])/2
            A=kron(eye(2),a)
            q=(12*A-p)/11
            t,U=np.linalg.eigh(a)
            F=U@np.diag(y(t)/(y(t)+y(1-t)))@adj(U)
            R=(55*q-48*kron(eye(2),F))/7
            effect(F);effect(R)
            close((7*R+48*kron(eye(2),F))/55,q)
            phases=[proj(d) for _ in range(3)]
            avg=sum(phases)/3
            f=3*avg@avg-2*avg@avg@avg
            effect(f)
            for z in phases:
                effect((1.25*avg-.25*z-.625*f)/.375)
    print('280 qubit pullbacks and 840 classical pullbacks with quantum memory')

def signals_and_coarse():
    count=0
    for a,h in ((.25,.75),(.5,.5),(.6,.5),(.83,.64),(.995,.87)):
        p=1/(3+h)
        last=-1
        for c in np.linspace(a,0,65):
            A,B=(1+c)/2,(1-c)/2
            r=(1-a*a)/(1-c*c)
            x=min(1.,B/(A*h*h))
            g=math.sqrt(x)
            m=[outer(np.array([g,sign]))/2 for sign in (1,-1)]
            m.append(eye(2)-m[0]-m[1])
            for op in m:
                effect(op)
            sig=[outer(np.array([math.sqrt(A),sign*math.sqrt(B)])) for sign in (1,-1)]
            states=[p*sig[0],p*sig[1],(1+h)*p*sum(sig)/2]
            # Dual certificate of optimality from the winning POVM
            dual=sum(M@S for S,M in zip(states,m))
            for S in states:
                pos(dual-S)
            win=(1-r)*(1+h)*p+r*np.trace(dual)
            close(win,(1+h)*p+p*r*((math.sqrt(1-c*c)-h) if x==1 else (1/h-h)*B))
            assert win>last
            last=win
            count+=1
    print(count,'ternary optimum scores and dual certificates, including the moving decoder')
    # The published older classical parameters fail complete testing.
    X=np.array([[0,1],[1,0.]])
    Z=np.diag([1.,-1])
    blocks=[eye(2)+X,eye(2)-X,Z-eye(2)]
    U=.5*(sum(map(norm1,blocks))+norm1(sum(blocks)))
    V=.5*sum(norm1(sum(blocks)-a) for a in blocks)
    close([U,V],[4,2+2*math.sqrt(2)])
    assert V>U
    T=np.roll((5*np.ones((3,3))-3*eye(3))/12,1,axis=1)
    last=-1
    for t in np.linspace(0,1/128,51):
        r=3*math.exp(t)/(5+3*math.exp(t))
        L=sum((t**j/math.factorial(j))*np.linalg.matrix_power(T,j) for j in range(13))*math.exp(-t)
        W=np.column_stack([r*L,np.full(3,1-r)])
        close(W.sum(axis=1),1)
        win=np.max((1-eye(3))@W/6,axis=0).sum()
        close(win,(3-W.min(axis=0).sum())/6)
        assert win>last
        last=win
    print('classical countercheck 4 < 2+2sqrt(2) and 51 strictly increasing scores')

def entropy_orders():
    # Direct differentiation and independent quadrature for K.
    def h(x):
        return -x*np.log(x)-(1-x)*np.log1p(-x)
    xs=np.linspace(0,.997,101)
    ys,weights=np.polynomial.legendre.leggauss(112)
    ys=(ys+1)/2
    W=(1-xs[:,None]**2)/(1-xs[:,None]**2+(xs[:,None]*ys)**2)**1.5
    def arrays(c):
        s=1-c*c
        t=np.sqrt(c*c+s*xs**2)
        F=h(.5-.5*t)
        K=W@(weights/(2*(1-c*c*ys**2)))
        off=t>0
        T=t[off]
        close(K[off],xs[off]**2/T**2+(1-xs[off]**2)*c*c*np.arctanh(T)/T**3)
        close(K[0],math.atanh(c)/c if c else 1)
        return F,s*K
    curves=[arrays(c) for c in np.linspace(0,.985,26)]
    for j,pair in enumerate(curves):
        for other in curves[:j]:
            for f,g in zip(pair,other):
                assert np.max(np.diff(f/g))<1e-10
    print('325 pairs of entropy and curvature ratios, 2626 independent integral evaluations')
    # Kernel coefficient for a rare label using qubit memory in two separate limits.
    for c in (0.,.21,.8,.99):
        for r in (.19,.88,1.):
            a,b=vec(c).T
            for theta in (.05,.00001):
                psi=[np.array([1.,0.]),np.array([math.cos(theta),math.sin(theta)])]
                G=np.column_stack([kron(s,z) for s,z in zip([a,b],psi)])
                qmat=np.linalg.qr(G)[0]
                rare=kron(a,np.array([0.,1.]))
                coeff=r*(1-np.linalg.norm(adj(qmat)@rare)**2)
                close(coeff,r*(1-c*c)/(1-c*c*math.cos(theta)**2))
                if theta<.0001:
                    close(coeff,r,1e-8)
    print('24 reference-assisted small-prior kernel coefficients')
    # Independent trace-norm test on two copies with correlated label blocks.
    count=0
    for k in range(75):
        v,u=sorted(rng.uniform(0,.99,2))
        r1=rng.uniform(.25,1)
        r2=r1*(1-u*u)/(1-v*v)
        H=[herm(random(3)) for _ in range(4)]
        def out(r,c):
            R=[r*outer(np.r_[z,0.])+(1-r)*np.diag([0.,0.,1.]) for z in vec(c).T]
            return sum(kron(kron(R[j//2],R[j%2]),h) for j,h in enumerate(H))
        assert norm1(out(r1,u))+1e-8 >= norm1(out(r2,v))
        count+=1
    print(count,'two-copy Hermitian trace-norm comparisons with correlated inputs')

def optimal_ordinary_gain():
    # Optimize the symmetric ternary experiment by an independent grid.
    # Formula for the source optimum uses stationarity of its 2x2 decoder.
    a,h=Q(2,3),Q(3,5)
    p,q=Q(5,18),Q(4,9)
    assert q+p*(1/h-h)*(1-a)/2==Q(40,81)
    assert q+p*(1-a*a)*(1-h)==Q(41,81)
    h0=math.sqrt(3/7)
    a0=(1+h0)/(4*h0)
    optimum=(1-h0)*(3*h0-1)**2/(16*h0*h0*(3+h0))
    def game(a,h):
        A,B=(1+a)/2,(1-a)/2
        x=np.minimum(1,B/(A*h*h))
        baseline=2*np.sqrt(A*B*x)-h*(A*x+B)
        return ((1-a*a)*(1-h)-baseline)/(3+h)
    close(game(a0,h0),optimum)
    count=0
    grid=np.linspace(.00001,1,1001)
    for a in np.linspace(.001,.999,249):
        h=3/(math.sqrt(16+24*a)-1)
        g=game(a,h)
        assert np.max(game(a,grid))<=g+1e-12
        assert g<=optimum+1e-12
        count+=len(grid)
    print(count,'ordinary guessing gain comparisons, maximum',round(optimum,10),'and exact 40/81 to 41/81 example')

if __name__=='__main__':
    print('NumPy',np.__version__,'seed',seed)
    pure_checks()
    flagged_ordinary()
    qutrit()
    signals_and_coarse()
    entropy_orders()
    optimal_ordinary_gain()
    print('Finite measurements passed. These checks do not prove the universal statements.')
