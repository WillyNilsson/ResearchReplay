#!/usr/bin/env python3
"""Numerical and exact diagnostics. These do not prove any asymptotic claim."""
import itertools as it
import math
from fractions import Fraction as F
import numpy as np

rng = np.random.default_rng(20261229)


def close(x, y, tol=4e-10):
    np.testing.assert_allclose(x, y, rtol=tol, atol=tol)


def unit(n):
    z = rng.normal(size=n) + 1j*rng.normal(size=n)
    return z/np.linalg.norm(z)


def cubic():
    """K=1 over F_11[i], i^2=-1, kappa=i. Matrix-free sparse actions."""
    p = 11
    d = p*p
    D = d*d
    def mul(z, w):
        a,b = z
        c,e = w
        return (a*c-b*e)%p, (a*e+b*c)%p
    def primitive(z):
        u=(1,0)
        for k in range(1, d):
            u=mul(u,z)
            if u==(1,0):
                return k==d-1
        return False
    c = next(z for z in it.product(range(p),repeat=2) if primitive(z))
    omega = np.exp(2j*np.pi/p)
    phase=np.zeros((p,p),complex)
    for a,b in it.product(range(p),repeat=2):
        y=(a,b)
        phase[a,b]=omega**((2*mul(c,mul(y,mul(y,y)))[0])%p)
    max_fourier=np.max(np.abs(np.fft.fft2(phase)))/p
    assert max_fourier <= 2+1e-10
    # In the computational basis the input is (i,j,k,l).
    # All four Weyl operators shift by a. The phase from the four
    # operators is omega**(2*b*(j+l-k-i)), independent of a.
    i,j,k,l=np.unravel_index(np.arange(D),(p,)*4)
    cols=np.tile(np.arange(D),p)
    rows=np.concatenate([np.ravel_multi_index(tuple((x+a)%p for x in (k,j,i,l)), (p,)*4)
                         for a in range(p)])
    data=np.concatenate([np.fft.ifft(phase[a])[2*(j+l-k-i)%p] for a in range(p)])
    # Transpose only the matrix indices of the second lab.
    rows_pt=(rows//d)*d+cols%d
    cols_pt=(cols//d)*d+rows%d
    def mv(u, pt=False):
        a,b=(rows_pt,cols_pt) if pt else (rows,cols)
        out=np.zeros(D, complex)
        np.add.at(out,a,data*u[b])
        return out
    for a,b in [(rows,cols),(rows_pt,cols_pt)]:
        close(np.sum(data[a==b]),d)
        close(np.sum(np.abs(data)**2),D)
        for ax,ay,bx,by in [(a//d,a%d,b//d,b%d),(a%d,a//d,b%d,b//d)]:
            v=(ay==by)
            part=np.zeros((d,d),complex)
            np.add.at(part,(ax[v],bx[v]),data[v])
            close(part,np.eye(d))
    x=unit(D)
    y=unit(D)
    for pt in [False,True]:
        close(np.vdot(x,mv(y,pt)),np.vdot(mv(x,pt),y))
    close(mv(mv(x,True),True),x)
    # Independent action via the Bell-basis description after transpose.
    def weyl(a,b):
        W=np.zeros((p,p),complex)
        t=np.arange(p)
        W[(t+a)%p,t]=omega**((b*(2*t+a))%p)
        return W
    grouped=x.reshape((p,)*4).transpose(0,2,1,3).reshape(d,d)
    exp=np.zeros_like(grouped)
    for a,b in it.product(range(p),repeat=2):
        W=weyl(a,b)
        vy=W.conj().flatten()/np.sqrt(p)
        ven=weyl(-a,-b).conj().flatten()/np.sqrt(p)
        z=(ven.conj()@grouped).reshape(p,p)
        exp+=phase[a,b]*np.outer(vy,(W@z@W).flatten())
    exp=exp.reshape((p,)*4).transpose(0,2,1,3).flatten()
    close(exp,mv(x,True))
    # Verify both signs, product matrix entries and the joint witness.
    s,t,u,v=[unit(d) for _ in range(4)]
    close(np.vdot(np.kron(s,t),mv(np.kron(u,v),True)),
          np.vdot(np.kron(s,v.conj()),mv(np.kron(u,t.conj()))))
    for sign in (-1,1):
        Px=(x+sign*mv(x,True))/2
        close((Px+sign*mv(Px,True))/2,Px)
        rank=(D+sign*d)//2
        diag_sum=(D+sign*np.sum(data[rows_pt==cols_pt]))/2
        close(abs(diag_sum/np.sqrt(D*rank))**2,rank/D)
    print(f'Cubic K=1: local dimension {d}, generator {c}, Fourier max {max_fourier:.9f}')
    print(f'Partial transpose reflection, both marginals, ranks {(D-d)//2}/{(D+d)//2} and matched overlaps passed')


def numerics():
    p=11
    P=256*p**3+1
    b=4+40*P
    B=17*100*(8*b+1)
    assert (P,b,B)==(340737,13629484,185360984100)
    K=B+1
    assert math.gcd(K,6)==1
    assert 2*(2+F(1,K))*F(2,11)+F(2,11)**2<1
    assert F(4,17)/4==1-4*F(4,17)
    assert F(5,8)*(1-F(1,17))==F(10,17)
    assert 2**17<3**12
    print('Exact exponents, sufficient K and union-bound constant passed')


def moments():
    # Normalized elementary symmetric polynomial, evaluated from its
    # combinatorial formula and independently through the recurrence.
    nchecked=0
    for n in range(2,51):
        for plus in range(n+1):
            values=[F(1),F(2*plus-n,n)]
            for j in range(2,n+1):
                y=((2*plus-n)*values[-1]-(j-1)*values[-2])/(n-j+1)
                exact=F(sum((-1)**i*math.comb(n-plus,i)*math.comb(plus,j-i)
                            for i in range(j+1)), math.comb(n,j))
                assert y==exact
                nchecked+=1
                values.append(y)
    # Baseline draft's even-degree lower envelope, in exact arithmetic.
    count=0
    for den in [2,3,7,10]:
        t=F(1,den)
        for k in [2,4,8,16,30]:
            n=256*den**2*k
            for z in range(-120,121):
                m=(n*z)//120
                m-= (m-n)%2
                x=F(m,n)
                v0,v1=F(1),x
                for j in range(2,k+1):
                    v0,v1=v1,(m*v1-(j-1)*v0)/(n-j+1)
                assert v1>=(t/2)**k*(x>=t)-(t/4)**k
                count+=1
    print(f'Krawtchouk checks: {nchecked} exact equalities and {count} exact envelope tests passed')


def parity():
    ell=12
    # More constraints than needed asymptotically. All nonzero dual words
    # have weight at least ell/4. Use all nonempty sets of syndromes.
    H=[int(s,2) for s in ['111111110000','111100001111','110011001100']]
    dot=lambda a,b: (a&b).bit_count()%2
    dual={0}
    for h in H:
        dual |= {v^h for v in dual}
    assert len(dual)==8 and min(v.bit_count() for v in dual if v)>=ell//4
    synd=np.array([sum(dot(h,x)<<i for i,h in enumerate(H)) for x in range(1<<ell)])
    z=1/16
    weights=np.array([v.bit_count() for v in range(1<<ell)])
    trace=(1+z)**(ell-weights)*(1-z)**weights
    for mask in range(1,256):
        a=((mask>>synd)&1).astype(float)
        beta=mask.bit_count()/8
        actual=np.mean(a*trace)
        stride=1
        while stride<len(a):
            p=a.reshape(-1,2,stride)
            u,v=p[:,0].copy(),p[:,1].copy()
            p[:,0],p[:,1]=u+v,u-v
            stride*=2
        a/=len(a)
        assert set(np.flatnonzero(a))<=dual
        close(a[0],beta)
        close(actual,a@(z**weights))
        assert np.abs(a)@(z**weights)<=beta*(1+8*z**(ell/4))+1e-12
    print('All 255 nonempty syndrome subsets passed the trace and Fourier bounds')

def flags_and_weights():
    # Test the ordering of registers in the two local flag construction.
    d=3
    def pt(x,n):
        return x.reshape(n,n,n,n).transpose(0,3,2,1).reshape(n*n,n*n)
    w=rng.normal(size=(d*d,d*d))+1j*rng.normal(size=(d*d,d*d))
    w=(w+w.conj().T)/2
    ma=np.trace(w.reshape(d,d,d,d),axis1=1,axis2=3)
    mb=np.trace(w.reshape(d,d,d,d),axis1=0,axis2=2)
    w-=np.kron(ma,np.eye(d)/d)+np.kron(np.eye(d)/d,mb)-np.trace(w)*np.eye(d*d)/d**2
    w/=max(np.linalg.norm(w,2),np.linalg.norm(pt(w,d),2))
    fs=[np.array([[1, -s*1j],[s*1j,1]])/2 for s in (1,-1)]
    def sector(i,j):
        a=pt(w,d) if i!=j else w
        if i:
            a=a.T
        return np.kron(np.kron(fs[i],fs[j]),a).reshape(
            2,2,d,d,2,2,d,d).transpose(0,2,1,3,4,6,5,7).reshape(4*d*d,4*d*d)
    z=sum(sector(i,j) for i in range(2) for j in range(2))
    close(z.imag,0)
    close(pt(z,2*d),z)
    close(pt(z,2*d).T,z)
    rho=(np.eye(4*d*d)+z/4)/(4*d*d)
    close(np.trace(rho.reshape((2*d,)*4),axis1=1,axis2=3),np.eye(2*d)/(2*d))
    close(np.trace(rho.reshape((2*d,)*4),axis1=0,axis2=2),np.eye(2*d)/(2*d))
    close(np.trace(rho@sector(0,0)),np.trace(w@w)/(16*d*d))
    assert np.min(np.linalg.eigvalsh(rho)) >= 0.75/(4*d*d)-1e-12
    print('Real local flags, both partial transposes, maximally mixed marginals and sector mean passed')

    # At K=1 test a small Gaussian block pencil, separately from the
    # large-parameter concentration argument, on the full Weyl label set.
    p=11
    i,j=np.indices((p,p))
    omega=np.exp(2j*np.pi/p)
    # Tr((1+4i)(x+iy)^3) in F_11[i]
    phases=omega**((2*(i**3-3*i*j**2-4*(3*i*i*j-j**3)))%p)
    a=np.fft.fft2(phases)/p
    close(a.imag,0.)
    L=128
    r=14
    labels=rng.integers(0,p,size=(L,2))
    diag=np.array([np.roll(a,(2*b,-2*c),axis=(0,1)) for c,b in labels])
    phase=np.array([omega**((2*(b*i-c*j))%p) for c,b in labels])
    close(np.fft.fft2(phases[None,:,:]*phase,axes=(1,2))/p,diag)
    assert np.max(np.mean(abs(diag)**2,axis=0)) < 2
    G=(rng.normal(size=(L,r,r))+1j*rng.normal(size=(L,r,r)))/np.sqrt(2*r)
    f=lambda z:np.einsum('lab,lij->abij',z,G)/math.sqrt(L)
    V,J=f(diag),f(phase)
    for arr in [G,V,J,f(phase.conj())]:
        assert np.max(np.linalg.norm(arr,ord=2,axis=(-2,-1))) < 12
    close(np.sum(abs(V)**2),np.sum(abs(J)**2))
    assert np.min(np.sum(abs(J)**2,axis=(-2,-1))) >= r/2
    print('Fourier shifts, Gaussian block weights and equality of squared norms passed')


def support_check():
    # Product polar reduction and support pairing on small complex examples.
    def raw(n):
        return rng.normal(size=(n,n))+1j*rng.normal(size=(n,n))
    for _ in range(48):
        X=raw(6)
        X=X@X.conj().T
        C=np.kron(raw(2),raw(3))
        C/=np.linalg.norm(C)
        u,s,v=np.linalg.svd(C)
        P=v.conj().T@np.diag(s)@v
        Q=u@np.diag(s)@u.conj().T
        def value(Y):
            return np.trace(X@Y@X@Y.conj().T).real
        assert value(C)<=math.sqrt(value(P)*value(Q))+1e-8
        root=v.conj().T@np.diag(np.sqrt(s))@v
        A=root@X@root
        A/=np.linalg.norm(A)
        sig=root@A@root
        assert np.trace(sig).real<=1+1e-9
        close(np.trace(sig@X),np.sqrt(value(P)))
    print('48 product polar and positive support checks passed')

if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled.')
    print('NumPy',np.__version__)
    numerics()
    cubic()
    flags_and_weights()
    support_check()
    moments()
    parity()
    print('Finite diagnostics passed. No asymptotic or novelty claim is certified by this script.')
