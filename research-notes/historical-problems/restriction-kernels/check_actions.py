"""Finite checks for actions.tex, standard Python. No existence theorem here."""
from fractions import Fraction
from itertools import product
from math import gcd


def require(x):
    if not x:
        raise AssertionError("finite test failed")


def tower():
    nblocks=0
    for p,maxa in [(2,11),(3,7),(5,5),(7,4)]:
        for a in range(1,maxa+1):
            for l in range(1,p**a+1):
                losses=[max(0,min(l,p**j)-(p-1)*p**(j-1)) for j in range(2,a+1)]
                segments=[max(0,min(l,p**j)-p**(j-1)) for j in range(2,a+1)]
                require(sum(segments)==max(0,l-p))
                require(all(x<=y for x,y in zip(losses,segments)))
                require((sum(losses)==sum(segments))==(p==2 or l<=p))
                nblocks+=1
    print("Tower interval checks:",nblocks)
    # A length-three block at two has positive loss with equality.
    require(min(3,4)-2==3-2>0)


def rank(A,p):
    A=[list(v) for v in A]
    r=0
    for j in range(len(A[0])):
        k=next((i for i in range(r,len(A)) if A[i][j]%p),None)
        if k is None:
            continue
        A[k],A[r]=A[r],A[k]
        inv=pow(A[r][j],-1,p)
        A[r]=[x*inv%p for x in A[r]]
        for k in range(r+1,len(A)):
            u=A[k][j]
            A[k]=[(x-u*y)%p for x,y in zip(A[k],A[r])]
        r+=1
    return r


def unipotent():
    for p in (2,3,5,7):
        total=nonzero=0
        for a,b,c,d in product(range(p),repeat=4):
            if (a*d-b*c-1)%p or (a+d-2)%p:
                continue
            total+=1
            g=(a,b,c,d)
            v=(1,0,0,1)
            s=[0,0,0,0]
            for i in range(p):
                s=[(x+y)%p for x,y in zip(s,v)]
                x,y,z,t=v
                v=tuple(u%p for u in (x*a+y*c,x*b+y*d,z*a+t*c,z*b+t*d))
            require(v==(1,0,0,1))
            require(any(s)==(p==2 and g!=(1,0,0,1)))
            nonzero+=bool(any(s))
        require(total==p*p)
        print("Prime, unipotents, nonzero Frobenius sums:",p,total,nonzero)


def pivots():
    # Coordinates are e_1,f_1,...,e_t,f_t. For a line D_i take
    # e_i as basis. A row or column with D_i the whole plane vanishes.
    total=0
    for p,t in [(3,3),(5,2)]:
        for weights in product(range(p),repeat=t*(t-1)//2):
            B=[[0]*t for i in range(t)]
            z=iter(weights)
            for i in range(t):
                for j in range(i):
                    B[i][j]=next(z)
                    B[j][i]=(-B[i][j])%p
            for s in product(range(1,p),repeat=t):
                for delay in product([0,1],repeat=t):
                    U=[[0]*(2*t) for i in range(2*t)]
                    for i in range(t):
                        for j in range(t):
                            U[2*i][2*j+1]=delay[i]*B[i][j]
                        U[2*i][2*i]=U[2*i+1][2*i+1]=-s[i]
                    require(rank(U,p)==2*t)
                    total+=1
    print("New evaluation matrices with independently scaled rows:",total)


def samples():
    for p,a in [(3,1),(3,2),(3,3),(5,1),(5,2),(7,1)]:
        n=p**a
        full=long=delayed=trivial=0
        for x,y,z,t in product(range(n),repeat=4):
            if (x*t-y*z-1)%n or (x+t-2)%p:
                continue
            delayed+=1
            if (x,y,z,t)==(1,0,0,1):
                trivial+=1
            if all(w%p==0 for w in (x-1,y,z,t-1)):
                continue
            full+=1
            # An independent determinant test of a primitive kernel.
            long+=gcd((x-1)*(t-1)-y*z,n)==n
        require(Fraction(long,full)==Fraction(1,p**(a-1)))
        require(Fraction(trivial,delayed)==Fraction(1,p**(3*a-1)))
        require(Fraction(full,delayed)==Fraction(p*p-1,p*p))
        print("Fixed probabilities at modulus",n,"full, delayed:",Fraction(long,full),Fraction(trivial,delayed))


if __name__=="__main__":
    tower()
    unipotent()
    pivots()
    samples()
