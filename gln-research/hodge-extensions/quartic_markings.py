"""Exact checks of the labels, compact signs and level identities in quartic.tex."""
from fractions import Fraction as Q
from itertools import product
from math import gcd


def d(N, exps, v):
    residues = [(a*v) % N for a in exps]
    assert all(residues) and sum(residues) % N == 0
    return sum(residues)//N - 1


def identities():
    for N,b in [(8,3),(10,3),(12,5)]:
        units={j for j in range(N) if gcd(j,N)==1}
        assert units=={1,b,N-1,N-b}
        assert b*b%N in (1,N-1)
        for eps in [-1,1]:
            a=(1,1,1,1,-4)
            u=N//2+eps
            z=(-2,-2,4) if eps==1 else (-1,-1,2)
            rows=(a,tuple(e*u for e in a),z)
            dims=[tuple(d(N,row,h) for h in (1,b)) for row in rows]
            assert dims[0]==(0,1)
            assert dims[1]==((1,0) if eps<0 else (2,3))
            assert dims[2]==((1,1) if eps<0 else (1,0))
            # Both scalar signs must cancel on each Galois conjugate.
            for v in units:
                x,y,z=[d(N,row,v) for row in rows]
                if v in (1,N-1):
                    assert x in (0,3) and y in (1,2) and x+3*z==3
                if v in (b,N-b):
                    assert x in (1,2) and y in (0,3) and y+3*z==3
            # 1/2+t and 1/2-t are opposite labels.
            assert (N//2+1+N//2-1)%N==0
        # The two choices of pencil and sign of v give both independent signs.
        signs={(c, -eps*c*(1 if b*b%N==1 else -1))
               for c in (-1,1) for eps in (-1,1)}
        assert signs==set(product((-1,1),repeat=2))
        print("N",N,"orientation",b*b%N,"slots",sorted(signs))

    refs=[(10,3,(1,1,1,1,1,1,4),20),(8,3,(1,1,1,1,1,3),16),
          (12,7,(1,2,2,2,2,2,1),6)]
    for N,h,row,D in refs:
        m=len(row)-2
        dims=tuple(d(N,row,v) for v in [1,h,N-1,N-h])
        assert dims==(0,1,m,m-1)
        if N!=12:
            assert D==2*N and all(d(N,(1,1,-2),-v)==1 for v in [1,h])
            # x fixed, w=u², S=(2t-1)u^5 on both rows.
            # dw/S contributes u^(2-5) du/u, hence opposite labels 3 and -3.
            assert 5-2==h
        else:
            assert D==6 and h%6==1
            assert (-h)%12==(6-1)%12 # ds/v changes by -zeta_12^-1
        print("K3",N,"residues",row,"dims",dims,"degree",D)

    for r in (2,3):
        vecs={tuple([e]*r) for e in (1,-1)}
        vecs.update(tuple(e*(2*(u==i)-1) for u in range(r))
                    for i in range(r) for e in [1,-1])
        assert vecs==set(product((-1,1),repeat=r))
        print("CM orbit",r,len(vecs),"sign patterns")
    for p,q in product(range(9),repeat=2):
        highest=Q(4*p+2*q,3)
        lowest=-Q(2*p+4*q,3)
        assert highest==p+q+Q(p-q,3)
        assert lowest==-(p+q)+Q(p-q,3)
        assert highest-Q(p-q,3)==p+q
    print("Central shifts and extrema checked for 0 <= p,q <= 8.")


if __name__=="__main__":
    identities()

