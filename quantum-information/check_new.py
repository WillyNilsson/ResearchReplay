#!/usr/bin/env python3
"""Finite adversarial tests of the revised paper. No external data or network."""
import itertools as it
import math
from decimal import Decimal as D, localcontext
import numpy as np

rng=np.random.default_rng(20261229)


def require(ok, label):
    if not ok:
        raise AssertionError(label)


def close(x,y,tol=3e-10):
    np.testing.assert_allclose(x,y,rtol=tol,atol=tol)


def dlog(x):
    # Scales can extend well below IEEE double range. Only take logs of mantissas.
    j=x.adjusted()
    return j*math.log(10)+math.log(float(x.scaleb(-j)))


def tiny_rectangle(k):
    # Alice and Bob have equal spectra (1,s)/(1+s). Keep both cross terms
    # in the actual density, but the B construction drops one of the pairs.
    # Work in the field of real Decimals with a formal third root of unity.
    with localcontext() as ctx:
        ctx.prec=2200
        z=D(0)
        one=D(1)
        s=D(-k).exp()
        eps=D(-900).exp()
        weights=[one,s,s,s*s]
        ref=[w/(1+s)**2 for w in weights]
        p=[w/(1+s) for w in weights]
        delta=eps*ref[1]
        rho=[[ref[i] if i==j else delta if i+j==3 else z
              for j in range(4)] for i in range(4)]
        M=[[z]*4 for _ in range(4)]
        spec=[]
        for i,j in [(0,3),(1,2)]:
            a,b=ref[i],ref[j]
            root=(a*b-delta**2).sqrt()
            normal=(a+b+2*root).sqrt()
            M[i][i]=(a+root)/normal
            M[j][j]=(b+root)/normal
            M[i][j]=M[j][i]=delta/normal
            high=(a+b+((a-b)**2+4*delta**2).sqrt())/2
            spec.extend([high,root**2/high])
        # Exact marginal product. Entropy deficit in nats at high precision.
        info=sum([x*x.ln() for x in spec])-sum([x*x.ln() for x in ref])
        require(info>0 and info<D('1e-700'),'very small positive information')
        l=1/(1+s).sqrt()
        rootp=[x.sqrt() for x in p]
        E=[[M[i][j]/l-(rootp[i] if i==j else z)
            for j in range(4)] for i in range(4)]
        # For this real symmetric example the two Bob bins are singletons.
        r=[2*sum(E[i][j]**2 for i in range(b,4,2) for j in range(4))
           for b in (0,1)]
        log_r=[math.ceil(dlog(a)) for a in r]
        require(all(abs(dlog(x)-round(dlog(x)))>0.01 for x in r),'avoid ambiguous bins')
        v=[max(0,dlog(p[i])-log_r[i%2]) for i in range(4)]
        threshold=1024*math.log(4)

        def keep(i,j):
            t=min(v[i],v[j])
            return (t>=threshold and max(v[i],v[j])<=2*t
                    and abs(dlog(p[i]/p[j]))<=t/64)
        require(keep(1,2) and not keep(0,3),'actual keep/discard thresholds')
        B=[[(rootp[i] if i==j else z)+(E[i][j] if keep(i,j) else z)
            for j in range(4)] for i in range(4)]
        S=[[M[i][j]/l-B[i][j] for j in range(4)] for i in range(4)]
        Z=[[sum(B[i][h]*B[j][h] for h in range(4)) for i in range(4)]
           for j in range(4)]
        t=min(v[1],v[2])
        lam=Z[1][2]/(p[1]*p[2]).sqrt()
        require(lam>0,'nonzero retained singular value')
        complete=dlog(p[0]/p[1])<=t/4
        require(complete==(k==100),'branch')
        # Field basis 1,ζ, ζ²=-1-ζ. Complex conjugation ζ → -1-ζ.
        def mul(x,y):
            a,b=x; c,d=y
            return (a*c-b*d,a*d+b*c-b*d)
        def conj(x):
            return (x[0]-x[1],-x[1])
        def times(x,r):
            return (x[0]*r,x[1]*r)
        def add(*xs):
            return tuple(map(sum,zip(*xs)))
        def norm(x):
            a,b=x
            return a*a-a*b+b*b
        def gram(cols):
            return [[add(*(mul(col[i],conj(col[j])) for col in cols))
                     for j in range(4)] for i in range(4)]
        def check_gram(cols,target,name):
            found=gram(cols)
            err=max(abs(found[i][j][h]-(target[i][j] if h==0 else z))
                    for i in range(4) for j in range(4) for h in (0,1))
            require(err<info*D('1e-100'),name)
        a=[(lam*w).sqrt() for w in p]
        if not complete:
            a[0]=(p[1]*(D(str(t))/8).exp()).sqrt()
            a[3]=z
            missing=a[1]*a[2]/a[0]
            ratio=missing**2/(lam**2*p[1])
            require(abs(dlog(ratio)+t/8)<1e-8,'missing corner squared distance')
        require(max(a[i]**2/p[i] for i in range(4))<D('1e-50'),'allocation')
        cols=[]
        for phase in [(one,z),(z,one),(-one,-one)]:
            col=[times(phase,a[0]),(a[1],z),(a[2],z),times(conj(phase),a[3])]
            if complete:
                err=add(mul(col[0],col[3]),times(mul(col[1],col[2]),-1))
                require(norm(err)<info**2,'product rectangle')
            cols.append([times(x,1/D(3).sqrt()) for x in col])
        for i in range(4):
            col=[(z,z)]*4
            col[i]=((Z[i][i]-a[i]**2).sqrt(),z)
            cols.append(col)
        check_gram(cols,Z,'rectangle ensemble')
        det=B[1][1]*B[2][2]-B[1][2]*B[2][1]
        us=[]
        ws=[]
        for col in cols:
            u=[times(col[i],1/B[i][i]) for i in range(4)]
            for i,j in [(1,2),(2,1)]:
                u[i]=times(add(times(col[i],B[j][j]),times(col[j],-B[i][j])),1/det)
            us.append(u)
            ws.append([times(add(col[i],*(times(u[j],S[i][j]) for j in range(4))),l)
                       for i in range(4)])
        check_gram(us,[[one if i==j else z for i in range(4)] for j in range(4)],'frame')
        check_gram(ws,rho,'returned ensemble')
        # A two by two unnormalized pure column of squared norm w has
        # squared smaller Schmidt coefficient 2 |det|²/(w+sqrt(w²-4 |det|²)).
        bill=z
        for col in ws:
            den=sum(norm(x) for x in col)
            dd=norm(add(mul(col[0],col[3]),times(mul(col[1],col[2]),-1)))
            if dd:
                b=2*dd/(den+(den**2-4*dd).sqrt())
                bill+=b*D(str(1+math.log(2)+dlog(den/b)))
        require(0<bill<info*10,'small information entropy estimate')
        print('Decimal precision 2200, k =',k, 'full rectangle =',complete,
              'log10(I) = %.2f'%(dlog(info)/math.log(10)), 'frame and ensemble passed')


def gaussian(d):
    return rng.standard_normal(d)+1j*rng.standard_normal(d)


def density(d):
    a=gaussian((d,d))
    a=a@a.conj().T
    return a/a.trace()


def root(a):
    t,U=np.linalg.eigh(a)
    return (U*np.sqrt(t.clip(0)))@U.conj().T


def entropy(w):
    w=w[w>0]
    return -w@np.log(w)


def spectral():
    # Test the logarithmic square-root bound against arbitrary references,
    # including spectra with tiny values. Off-diagonal W cannot be dropped.
    ratios=[]
    for d in [2,3,6,9,20]:
        for _ in range(30):
            a=density(d)
            p=np.exp(-rng.uniform(0,100,d)); p/=sum(p)
            t=np.linalg.eigvalsh(a)
            Drel=-entropy(t)-a.diagonal().real@np.log(p)
            diff=root(a)-np.diag(np.sqrt(p))
            weight=abs(np.log(p[:,None])-np.log(p))
            require(np.sum(abs(diff)**2)<=Drel+1e-10,'Hellinger')
            ratios.append(np.sum(abs(diff)**2*weight)/Drel)
    require(max(ratios)<20,'finite weighted estimate')
    print('150 weighted square-root tests, maximum observed W/D = %.4f'%max(ratios))
    maxratio=0.
    count=0
    for m,n in [(2,3),(3,7),(4,5),(2,19)]:
        for _ in range(7):
            dim=m*n
            a=density(dim)
            ref=np.exp(-rng.uniform(0,9,dim)); ref/=sum(ref)
            eta=10**rng.uniform(-5,-0.05)
            tar=a*eta+np.diag(ref)*(1-eta)
            p=np.exp(np.ceil(np.log(ref)))
            l=np.sqrt(ref/p)
            X=tar/l/l[:,None]-np.diag(p)
            T=sum(abs(np.linalg.eigvalsh(X)))
            M=root(X+np.diag(p))
            E=M-np.diag(np.sqrt(p))
            allb=[]; prob=[]; cost=0.
            for i in range(m):
                for val in np.unique(p[n*i:n*(i+1)]):
                    idx=np.nonzero(p[n*i:n*(i+1)]==val)[0]+n*i
                    b,Q=np.linalg.eigh((E@E)[np.ix_(idx,idx)])
                    w=(M[:,idx]@Q)*l[:,None]
                    close((M+np.sqrt(val)*np.eye(dim))@(E[:,idx]@Q),X[:,idx]@Q)
                    for j in range(len(idx)):
                        lam=np.linalg.svd(w[:,j].reshape(m,n),compute_uv=False)**2
                        cost+=sum(lam)*entropy(lam/sum(lam))
                    allb.extend(b);prob.extend([val]*len(b))
            allb=np.array(allb);prob=np.array(prob)
            for s in np.linspace(0,45,91):
                mass=sum(allb[allb<=prob*np.exp(-s)])
                bound=T*min(1,(1+m/(1-math.exp(-1)))*math.exp(-s/2))
                require(mass<=bound+2e-12,'classical-side tail')
                count+=1
            maxratio=max(maxratio,cost/T)
            require(cost<=T*(math.log(4*math.e*m)+2+2*math.log(1+m/(1-1/math.e))),'trace budget')
    print(count,'classical-side tail and 28 full ensemble checks, max entropy/T = %.4g'%maxratio)


def bell_and_flags():
    count=0
    for d in [2,3,4,5]:
        for r in sorted(set([1,2,d*d//2,d*d-1,d*d])):
            w=np.linalg.qr(gaussian((d*d,r)))[0].reshape(d,d,r)
            bell=np.einsum('abi,cdi->acbd',w,w.conj()).reshape(d*d,d*d)/math.sqrt(r)
            eig=np.linalg.svd(bell,compute_uv=False)**2
            close(sum(eig),1)
            require(eig[0]+1e-12>=r/d**2,'full Bell overlap')
            f=np.kron(np.array([[0,1],[1,0]]),np.eye(r))
            ident=np.eye(2*r)
            U=((ident+f)+1j*(ident-f))/2
            close(U@U.T,f);close(U@U.conj().T,ident)
            data=(U@U.T/math.sqrt(2*r)).reshape(2,r,2,r)
            close(data[0,:,0,:],0);close(data[1,:,1,:],0)
            close(data[0,:,1,:],np.eye(r)/math.sqrt(2*r))
            blocks=np.tile(eig/2,2)
            for a in [0.1,0.5,1,1.3,3,10,math.inf]:
                def H(t):
                    if a==1: return entropy(t)
                    if a==math.inf: return -math.log(t[0])
                    return math.log(sum(t**a))/(1-a)
                close(H(blocks)-H(eig),math.log(2))
            require(2*np.linalg.matrix_rank(bell)==np.linalg.matrix_rank(
                np.kron(np.eye(2),bell)),'order zero flags')
            count+=1
    print(count,'full Bell and branch-switch examples including rank and endpoint orders')


def delayed():
    count=0
    gains=0
    for n in range(2,25):
        for window in range(1,n):
            N=n-window
            L=n-1
            for g in [1,3,29]:
                q=(16*(g+1)*n+window-1)//window
                f1=q-4
                f2=window*f1
                require(L*(min(q*n,8*q*window)-n)>=n*f2,'small interpolation factor')
                require(window*q-4*(L+window)-n>2*g*n,'high gap')
                q0=16*n*(g+1)
                require(q0//(2*n)-1>2*g and 3*q0>=8*n,'simple variant')
                for i in range(N+1):
                    for j in range(N+1-i):
                        s=i+j
                        Dgap=j*n-s
                        for a in range(N+1-s):
                            for b in range(N+1-s-a):
                                m=s+a+b
                                if not m: continue
                                need=a*f1+b*f2+3*m
                                if j==0:
                                    got=3*i+(a if b==0 else b*L)*(q-1)
                                    require(b==0 or b*L>=a+b*window,'orientation count')
                                    require(got>=need,'case without old Q')
                                else:
                                    require(Dgap==j*L-i and Dgap>=j*window and
                                            Dgap>=n-s and i+j*L<=2*j*n,'surplus')
                                    require(q*Dgap>=32*n,'margin')
                                    require(2*q*Dgap+b*f2>=need,'case with old Q')
                                count+=1
                for k in range(n,6*n+1):
                    require(2*(k//n)*n>k,'block filling')
                    gains+=1
    print(count,'exact short-word pattern bounds and',gains,'long-block counts')
    checks=0
    for H in [1,19,10**5]:
        mult=32*(H+1)+1
        for L in [1,2,3,5,11,37,85]:
            for z in range(L+1):
                for fac in [1.,1.001,1.25,1.999999]:
                    if z==L and fac>1: continue
                    u=math.ldexp(fac,z-L)
                    f=0; upper=0
                    for j in range(L+1):
                        ratio=u*2**(L-j)
                        r=mult if j==0 else 1
                        f+=r*(1-math.log2(1+2**(-3*ratio)))
                        upper+=r*min(1,2*H*ratio)
                    require(2*f-upper-.25>=(mult+z)/4,'scale gap')
                    checks+=1
    print(checks,'multiscale endpoint and transition inequalities')


def profile_weights():
    # Double all lengths to handle odd totals exactly.
    count=0
    for k in range(1,6):
        for x in it.product(range(6),repeat=k):
            total=sum(x)
            h=x.index(max(x))
            w=[0]*k
            g=[[0]*k for _ in x]
            if 2*max(x)>=total:
                for j in range(k):
                    if j!=h: g[j][h]=g[h][j]=2*x[j]
                w[h]=2*(2*x[h]-total)
            else:
                cells=[i for i in range(k) for _ in range(2*x[i])]
                for i,j in zip(cells[:total],cells[total:]):
                    g[i][j]+=1;g[j][i]+=1
            require(all(g[i][i]==0 and w[i]+sum(g[i])==2*x[i]
                        for i in range(k)),'exact marginal weight')
            require(sum(w)+sum(map(sum,g))//2==max(total,2*max(x)),'joint weight')
            count+=1
    print(count,'integer demand lists with exact half-sum or dominant total')


def flips():
    # On N=n+1 signs, reduce the bit flip chain to its Hamming levels.
    count=0
    for n in range(3,28):
        N=n+1
        for deg in range(1,1+n//3):
            coeffs=rng.integers(-5,6,size=deg+1)
            def value(j):
                return sum(int(a)*j**d for d,a in enumerate(coeffs))
            def weighted(j):
                return (2*j-N)*value(j)
            def form(f):
                return sum(math.comb(N,j)*f(j)*(j*f(j-1)+(N-j)*f(j+1))
                           for j in range(N+1))
            p=[math.comb(n,j)*value(j)*value(j+1) for j in range(n+1)]
            require(2*N*sum(p)==form(value),'flip pairing')
            require(2*N*sum(a*(2*j-n)**2 for j,a in enumerate(p))==
                    form(weighted)+form(value),'flip second moment')
            count+=1
    print(count,'exact adjacent-root and cube-flip moment identities')
    # Enumerate extremal nonnegative polynomials and check their factorizations.
    trials=0
    for n in range(3,15):
        for r in range((n-1)//2+1):
            grid=list(range(r,n+1-r))
            for d in range(2,min(len(grid),7),2):
                for roots in it.combinations(grid,d):
                    vals=[math.prod(x-y for y in roots) for x in grid]
                    if min(vals)<0<max(vals): continue
                    if min(vals)<0: vals=[-x for x in vals]
                    left=next(i for i,v in enumerate(vals) if v)
                    boundary=left%2
                    pairs=list(roots)
                    if boundary:
                        require(pairs.pop()==grid[-1] and pairs.pop(0)==grid[0],'end roots')
                    require(all(b==a+1 for a,b in zip(pairs[::2],pairs[1::2])),'adjacent roots')
                    def f(j):
                        return math.prod(j-a for a in pairs[1::2])
                    def endpoint(j):
                        return (j-grid[0])*(grid[-1]-j) if boundary else 1
                    require(vals==[endpoint(j)*f(j)*f(j+1) for j in grid],'grid factorization')
                    trials+=1
    print(trials,'finite extremal grid-polynomial factorizations')


def codes():
    # A small even parity subspace and its two cosets. Compare uniform
    # averages to the dual Fourier formula before tensor-product estimates.
    trials=0
    for m in range(2,10):
        w=rng.uniform(-1,1,m)
        for t in (0.,0.05,0.5):
            for h in (0,1):
                vals=[np.prod(1+t*w*np.array(signs))
                      for signs in it.product((-1,1),repeat=m)
                      if sum(x==-1 for x in signs)%2==h]
                close(np.mean(vals),1+(-1)**h*t**m*np.prod(w))
                trials+=1
    print(trials,'coset cancellations against exact product expansion')


if __name__=='__main__':
    print('NumPy',np.__version__,'seed 20261229')
    tiny_rectangle(100)
    tiny_rectangle(700)
    spectral()
    bell_and_flags()
    delayed()
    profile_weights()
    flips()
    codes()
    print('Finite checks passed. These tests do not establish asymptotic bounds or priority.')
