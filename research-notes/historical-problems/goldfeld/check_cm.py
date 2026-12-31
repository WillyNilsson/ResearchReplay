"""Finite lattice and local arithmetic tests for the ramified CM sections."""
if not __debug__:
    raise SystemExit("Run without -O so assertions are enabled.")
from itertools import product, combinations
from collections import Counter
import numpy as np

def gf2_rank(rows):
    basis={}
    for x in rows:
        x=int(x)
        while x:
            t=x.bit_length()-1
            if t not in basis:
                basis[t]=x
                break
            x^=basis[t]
    return len(basis)

def rank_mod_2(a):
    return gf2_rank([sum((int(c)&1)<<i for i,c in enumerate(row)) for row in a])

def matrices():
    coeffs=np.array(list(product(range(4),repeat=8)),dtype=int)
    def S1(x):
        a,b=x[:,:4],x[:,4:]
        return (((a-a[:,0,None])%2==0).all(axis=1)
          & ((b[:,0::2]-b[:,1::2])%2==0).all(axis=1)
          & (((a[:,1]-a[:,0]-a[:,3]+a[:,2])+2*(b[:,0]-b[:,2]))%4==0))
    xs=coeffs[S1(coeffs)]
    assert len(xs)==1024
    for u in [1,3]:
        def pmul(x):
            return np.c_[2*u*x[:,4:],x[:,:4]]
        assert S1(pmul(xs)).all()
        for i,j in product([0,1],repeat=2):
            signs=np.array([1,(-1)**i,(-1)**j,(-1)**(i+j)]*2)
            assert S1(xs*signs).all()
        basis=np.array([[1,1,1,1,0,0,0,0],[0,2,0,2,0,0,0,0],
                         [0,0,0,2,0,0,1,1],[0,0,0,0,0,0,0,2]])
        basis=np.r_[basis,pmul(basis)]
        assert S1(basis).all()
        gen=(coeffs@basis)%4
        assert S1(gen).all()
        assert len(np.unique(gen,axis=0))==1024
        def num(x,y):
            a,b=x[:,:4],x[:,4:]
            c,d=y[:,:4],y[:,4:]
            return a@c.T -2*u*(b@d.T)+2*u*(a[:,::2]@d[:,::2].T-b[:,::2]@c[:,::2].T)
        z=num(xs,xs)
        assert not (z%4).any()
        assert rank_mod_2(num(basis,basis)//4)==8
        f=xs[:,0,None]
        h=xs[:,4,None]+xs[:,6,None]
        assert not (((z-z.T)//4 - (f@h.T+h@f.T))%2).any()
        print(f'S1-S3, u={u}: {len(xs)} mod-4 classes, {len(xs)**2} ordered pairs verified')
    xs=np.array([v for v in product(range(4),repeat=4) if (v[0]-v[1])%2==0],dtype=int)
    for r in [1,3]:
        # pi^2=2*pi-2r
        A,B=xs[:,:2],xs[:,2:]
        z= -A@A.T -2*B@A.T -2*r*B@B.T
        assert not (z%2).any()
        assert not (((z-z.T)//2 -(A@B.T-B@A.T))%2).any()
        print(f'R1-R2, r={r}: {len(xs)**2} mod-4 ordered pairs verified')

def local():
    # pi^2=2u+2s*pi
    checked=[0,0]; horizontal=[0,0]
    for s,u,v,c,e in product([0,1],[1,3,5,7],range(8),[1,3,5,7],[0,1]):
        t=(-1)**e
        byres={}
        for a,b in product(range(8),repeat=2):
            const=(1-t*c)*a-2*u*t*v*b
            sec=(1-t*c)*b-t*v*(a+2*s*b)
            if sec%2: continue
            assert const%2==0
            x,y=const//2,sec//2
            checked[v%2]+=1
            if v%2:
                assert a%2==0 and (x-b)%2==0
            else:
                z=(1-c)//2+e
                assert (x-z*a)%2==0
                assert (y-z*b-(v//2)*a)%2==0
            byres.setdefault((a%2,b%2,x%2,y%2),[]).append((a,b,x,y))
        # Equal horizontal residual cochains and identical local twist.
        for group in byres.values():
            for (a0,b0,x0,y0),(a1,b1,x1,y1) in product(group,repeat=2):
                horizontal[v%2]+=1
                V=((a1-a0)//2)%2
                if v%2: assert V==0
                else: assert ((x1-x0)//2-z*V)%2==0
    print('Split/inert local rows verified',checked,'matching horizontal pairs',horizontal)

def edges():
    for s in [1,2]:
        g=tuple(range(2**s))
        freq=Counter()
        for z in product([0,1],repeat=len(g)):
            if sum(z)%2: continue
            bits=[]
            for theta in range(s):
                bit=sum(z[i] for i in g if (i>>theta)&1)%2
                bits.append(bit)
                for h in range(2):
                    m=[((i>>theta)&1)^h for i in g]
                    vals=[sum(z[j]*m[j^i] for j in g)%2 for i in g]
                    assert vals==[bit]*len(g)
            freq[tuple(bits)]+=1
        assert len(freq)==2**s and len(set(freq.values()))==1
        print('Augmentation and projected bits',s,dict(freq))


if __name__ == '__main__':
    matrices()
    local()
    edges()
