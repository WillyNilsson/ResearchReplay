"""Reproduce the referee checks with Python 3 and NumPy."""
from fractions import Fraction as R
from math import comb
import numpy as np
rng=np.random.default_rng(128322)
def adj(a): return a.conj().swapaxes(-2,-1)
def rnd(d): return rng.normal(size=(d,d))+1j*rng.normal(size=(d,d))
def tr(a,q,pos=False):
    ev=np.linalg.eigvalsh(a)
    return ((ev.clip(min=0) if pos else abs(ev))**q).sum(axis=-1)
for n in range(5,8): # all n>=6 have identical moments through order 5
    def m(k): return R(sum(comb(k,i) for i in range(k+1) if (k-2*i)%n==0),2**k)
    u=[R(x,3) for x in (-1,-7,4,4)]
    if n==5:
        u=[x*6/7 for x in u]
        u[0]+=R(1,7)
    def um(k):return sum(x*m(i+k) for i,x in enumerate(u))
    assert um(0)==um(2) and um(0)-2*um(1)+um(2)==2
    assert (2*m(0)-3*m(1)+m(3))/4==R(1,2)
    assert (3*m(2)-2*m(1)-m(4))/4==R(9,32)
assert 2/(27*R(9,32)*R(25,32)**2)==R(65536,151875)<R(1,2)
print("Exact moments and bound passed")
ps=[1,1.001,1.99,2,2.01,4,20,500]
ns=[5,6,7,9,13,22]
mins=[100,100]; eq=0; count=[0,0]
for n in ns:
    z=np.exp(2j*np.pi*np.arange(n)/n)[:,None,None]
    for k in range(110):
        d=1+k%6
        X=rnd(d)*10**rng.uniform(-2,1)
        H=rnd(d)
        pos=k%2==0
        H=H@adj(H) if pos else H+adj(H)
        if k%5==1 and d>1: H[-1]=0; H[:,-1]=0
        if k%5==2: X=-H/2
        if k%5==3:
            d=2; X=np.array([[0,1],[0,0]]); H=np.eye(2)
            C=np.eye(d)+10**rng.uniform(-9,-2)*rnd(d)
            X=C@X@adj(C); H=C@H@adj(C)
        F=H+z*X+adj(z*X)
        for p in ps:
            t=1/(1+p); q=1-t
            for mode in range(1+pos):
                gap=tr(F,q,mode).mean()/tr(H,q,mode)-2**(-t)
                assert gap>=-2e-10,(n,k,p,mode,gap)
                count[mode]+=1; mins[mode]=min(mins[mode],float(gap))
            E=z*np.array([[0,1],[0,0]])
            eq=max(eq,float(abs(tr(np.eye(2)+E+adj(E),q).mean()/2-2**(-t))))
assert eq<1e-7
print("absolute and positive tests",count,"minimum gaps",mins,"max equality error",eq)
# Choose isometric blocks V_j and solve for S_j. No mutual orthogonality imposed.
low=1e10; cases=0
for n in ns:
    z=np.exp(2j*np.pi*np.arange(n)/n)[:,None,None]
    for d in (1,2,4):
        for k in range(10):
            V=np.linalg.qr(np.vstack([rnd(d)+4*np.eye(d) for _ in range(n)]))[0].reshape(n,d,d)
            H=rnd(d); H=H+adj(H); H/=np.linalg.norm(H,2)
            X=rnd(d)/d
            A=(H+z*X+adj(z*X))/n
            IV=np.linalg.inv(V); S=adj(IV)@A@IV
            for r in range(2,n-1):
                assert np.max(abs((z**r*(adj(V)@S@V)).sum(axis=0)))<1e-9
            for p in ps[:-1]:
                ratio=tr(S,p).sum()/tr(H,p)
                assert ratio>=n/2-1e-9
                low=min(low,float(ratio*2/n)); cases+=1
print("cyclic graph cases",cases,"minimum ratio relative to n/2",low)
assert 3**(-.5)<2**(-.5)
print("n=3 scalar failure confirmed analytically for H=X=1")
