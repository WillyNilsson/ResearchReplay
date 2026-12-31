"""Small independent algebra checks for euler.tex. Standard Python, no external packages.
These examples check the specified identities only.
"""
from fractions import Fraction as F
from itertools import product, permutations
from math import gcd


def rationals(B):
    return [F(a,b) for b in range(1,B+1) for a in range(-B,B+1) if gcd(a,b)==1]


def check_products(B=9):
    hits = 0
    for s,x,y in product((-1,1),rationals(B),rationals(B)):
        N=(x*x-s)*(y*y-s)
        if N.denominator!=1 or N in (0,1):
            continue
        t=s*x*x
        tprime=s*y*y
        V=x*y*(t-1)
        assert t!=1 and V**2==t*(t-1)*(t+N-1)
        assert tprime==(t+N-1)/(t-1)
        if V:
            assert y==V/(x*(t-1))
            m=(3*t*t+2*(N-2)*t+1-N)/(2*V)
            t2=m*m-(N-2)-2*t
            assert t2-1==((t-1)**2-N)**2/(4*V*V)
            assert (t2==1)==(t==tprime)
        else:
            assert s*(1-N) in (x*x,y*y)
        hits+=1
    assert (1+F(34,13)**2)*(1+F(12,5)**2)==53
    assert (F(11,3)**2-1)*(F(5,4)**2-1)==7
    return hits


def check_halving(B=4):
    hits=0
    for a,b,c in permutations(range(-B,B+1),3):
        if len({a*a,b*b,c*c})!=3:continue
        u=7
        es=(u-a*a,u-b*b,u-c*c)
        v=-a*b*c
        A=a*b+b*c+c*a
        B1=a+b+c
        for t in (0,1,2,3):
            assert (t-es[0])*(t-es[1])*(t-es[2])-(-v-B1*(t-u))**2==(t-u)*(t-u-A)**2
        hits+=1
    return hits


def check_minors(B=1):
    hits=0
    for coords in product(range(-B,B+1),repeat=8):
        def det(i,j):
            return coords[2*i]*coords[2*j+1]-coords[2*j]*coords[2*i+1]
        A, B1, C, D1, E, D=det(0,1),det(0,2),det(0,3),det(1,2),det(1,3),det(2,3)
        if A*B1*C*D1*E*D==0:continue
        a=-C*D1
        b=-B1*E
        assert a-b==A*D
        u=F(5,7)
        v=-(C+E*u)/D
        w=(B1+D1*u)/D
        t=-E*D1*u
        assert t+a==D*D1*v and t+b==-D*E*w
        assert t*(t+a)*(t+b)==(D*D1*E)**2*u*v*w
        hits+=1
    return hits


if __name__=="__main__":
    print("Rational product specializations", check_products())
    print("Halving identities",check_halving())
    print("Diagonal pairs",check_minors())
    for m in (-7,-1,0,2,103):
        n=225*(9+16*m)
        assert (n//9,n//25,(n-9)//16)==(225+400*m,81+144*m,126+225*m)
    print("All checks passed.")
