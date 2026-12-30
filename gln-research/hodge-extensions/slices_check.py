"""Exact finite checks for the generic section and divisor index notes.

Run with Python 3. No test decides whether a geometric cycle exists.
"""
from fractions import Fraction as F
from itertools import product, permutations
from math import comb


def det3(m):
    return sum(sign*m[0][i]*m[1][j]*m[2][k]
               for (i,j,k),sign in zip(permutations(range(3)),[1,-1,-1,1,1,-1]))


def verify_gram():
    total=0
    for N in range(3,18):
        for signs in product([-1,1],repeat=9):
            m=[[signs[3*i+j]*N**(1+(i==j)) for j in range(3)] for i in range(3)]
            assert det3(m)!=0
            total+=1
    assert det3([[4,-2,-2],[-2,4,-2],[-2,-2,4]])==0
    print(total,'signed nonsingular Gram matrices and the singular N=2 boundary.')


def mul(a,b,c):
    return a[0]*b[0]-c*a[1]*b[1],a[0]*b[1]+a[1]*b[0]


def verify_turn():
    count=0
    for c,h in product([F(1,17),F(2,7),F(1),F(4),F(93,7),F(122)],
                       [F(1,7),F(1,3),F(1),F(7,3),F(31)]):
        t=h/2
        a,b=F(1),F(0)
        n=0
        while a>0:
            a,b=mul((a,b),(1,t),c)
            n+=1
        assert b>0
        while b>0:
            a,b=mul((a,b),(1,t),c)
            n+=1
        assert n>=2 and 0<=-b<t*(-a)
        den=a*a+c*b*b
        g=(-a/den,b/den)
        assert abs(g[1])<g[0]*h
        assert mul(g,(a,b),c)==(-1,0)
        # With D=1, E=h the two rational choices give g.
        left=(g[0]-g[1]/h)/2
        right=(g[0]+g[1]/h)/2
        assert min(left,right)>0 and (left+right,-h*(left-right))==g
        col1=mul((1,-h),(a,b),c)
        col2=mul((1,h),(a,b),c)
        assert col1[0]*col2[1]-col1[1]*col2[0]==2*h*den>0
        count+=1
    for m in range(3,13):
        good=[b for b in product((0,1),repeat=m)
              if len({(i+j)%m for i,j in enumerate(b)})==m]
        assert good==[(0,)*m,(1,)*m]
    print(count,'exact rational turns and correction determinants. Cyclic choices checked from 3 to 12.')


def verify_growth():
    count=0
    for n in range(2,11):
        for j in range(1,n):
            s=n-j
            # Leading coefficient of (dL)^s c(T)(1+dL)^(-s) in d^n.
            assert comb(s+j-1,j)==comb(n-1,j)
            for k,w in product(range(9,53),range(15)):
                if j%2 and (k%2 or w%2):continue
                sign=1 if j%2 else -1
                D=lambda x:x*(x+sign)//2
                loss=F(D(k+w)-D(k),2)
                assert loss==F(w*(2*k+w+sign),4)
                assert (loss>0)==(w>0)
                c=11
                assert loss/F(s*k+c)-F(w,2*s)==F(w*(s*(w+sign)-2*c),4*s*(s*k+c))
                count+=1
    print(count,'group differences, parity and normalized error identities.')


def verify_lifting():
    def poly(a,N):
        return [sum(a[i]*a[j] for i in range(N) for j in range(N) if i+j==k)
                for k in range(N)]
    count=0
    for N in range(1,35):
        for c in (0,1):
            # Two truncated polynomial rings at the two possible roots.
            a=([c,1]+[0]*N)[:N]
            for _ in range((N-1).bit_length()):
                sq=poly(a,N)
                a=[3*sq[k]-2*sum(sq[i]*a[k-i] for i in range(k+1)) for k in range(N)]
            assert a==[c]+[0]*(N-1)
            count+=1
    print(count,'truncated idempotent lifts by iterating 3x²−2x³.')


if __name__=='__main__':
    if not __debug__:raise SystemExit('Enable assertions.')
    verify_gram()
    verify_turn()
    verify_growth()
    verify_lifting()
