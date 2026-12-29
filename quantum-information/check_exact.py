#!/usr/bin/env python3
"""Integer/rational certificate of algebraic steps in Theorems 2.3-2.5 of binary.tex.

The overlap lemma uses simultaneous block effects with an arbitrary finite
memory. The two eigenvalues 0,1 of the memory projection give 3 by 3 blocks.
This script checks the two squared-norm identities for every parameter by
polynomial interpolation, plus the complemented noncommutative word identity.
It is not a proof of the analytic steps or a Lean certificate.
"""
from fractions import Fraction as Q
from itertools import product

if not __debug__:
    raise SystemExit('Use Python with assertions enabled.')

def circle(j):
    x=Q(j,10)
    return (1-x*x)/(1+x*x), 2*x/(1+x*x)

def check_defects():
    # Parameterize v, s=sqrt(1-v^2) and b=sqrt(r), a=sqrt(e)
    # as two rational circles. Let D=(1+x^2)^2(1+y^2)^2.
    # Every entry of uW and u^2 has denominator dividing D, with
    # numerator of degree <=4 in EACH variable after bringing to D.
    # The same holds for e*r*s^2 and the entries of X X^T.
    # Thus all differences checked below, times D^2, have bidegree
    # at most (8,8). Vanishing on a 9 by 9 grid proves both identities
    # by univariate interpolation twice. The circles cover the whole
    # boundary arc on [0,1], which includes the needed parameters.
    grid=range(1,10)
    assert len(set(Q(j,10) for j in grid))==9
    for i,j in product(grid,repeat=2):
        v,s=circle(i)
        b,a=circle(j)
        r,e=b*b,a*a
        assert v*v+s*s==1 and r+e==1
        u2=v*v+e*s*s
        # The target columns in a real basis are (1,0), (v,s).
        # K = e*(|1><2| - |2><1|) on that plane.
        X=[a,0,-b*v]
        M0=[[v,e*s,0],[-e*s,v,0],[0,0,u2]]
        M1=[[v,-e*s,a*b*s*s],[e*s,v,-a*b*s*v],[0,a*b*s,u2]]
        d0=[e*r*s*s,e*r*s*s,u2*(1-u2)]
        for M,slot in ((M0,0),(M1,1)):
            for h,k in product(range(3),repeat=2):
                defect=(u2 if h==k else 0)-sum(row[h]*row[k] for row in M)
                if slot:
                    expected=(1-u2)*X[h]*X[k]
                else:
                    expected=d0[h] if h==k else 0
                assert defect==expected, (i,j,h,k,slot)
    print('Two 3 by 3 matrix identities, bidegree at most (8,8), exact 9 by 9 interpolation grid')

def add(*polys):
    out={}
    for p in polys:
        for word,c in p.items():
            out[word]=out.get(word,0)+c
    return {w:x for w,x in out.items() if x}

def scale(c,p):
    return {w:c*x for w,x in p.items()}

def mul(*polys):
    if not polys:
        return {'':1}
    z=polys[0]
    for b in polys[1:]:
        z=add(*({w+v:c*d} for w,c in z.items() for v,d in b.items()))
    return z

def complement():
    # L=K[I], D=K[P], T=survival projection. No factors are permuted.
    L,D,T=({'L':1},{'D':1},{'T':1})
    I={'':1}
    def bracket(U,V):
        return add(mul(U,add(L,scale(-2,V)),U),mul(U,V),mul(V,U))
    assert add(bracket(T,D),bracket(add(I,scale(-1,T)),add(L,scale(-1,D))))==L
    # Mutation control. An incorrect sign in the cross term must fail.
    assert add(bracket(T,D),bracket(add(I,scale(-1,T)),add(L,D)))!=L
    print('Complement identity holds in the free word algebra; wrong-sign control rejected')

def bell_derivative():
    # d[N(z)/D(z)]/dz has numerator 7 z^9 (210 - 84 z^2 - 144 z^11 - 48 z^13).
    N={'z'*10:21,'z'*12:-7}
    den={'':7,'z'*11:48}
    def deriv(P):
        return {key[1:]:len(key)*coef for key,coef in P.items() if key}
    assert add(mul(deriv(N),den),scale(-1,mul(N,deriv(den))))=={
        'z'*9:7*210,'z'*11:-7*84,'z'*20:-7*144,'z'*22:-7*48}
    assert 210-84-144-48+Q(84*2+144*11+48*13,100)==-Q(4224,100)
    assert (Q(48,55)-Q(3,11))*Q(7,55)-Q(3,11)**2==Q(6,3025)
    print('Bell decoder derivative polynomial and strict rational upper bound passed')

def clipping():
    # x=phi(z), z^2=x(2-x), t>0. Multiply the identity
    # w^2-z^2=(w-t*x)^2 by (2t)^2 before polynomial expansion.
    # Words are sorted only here, for commuting scalar variables.
    def comm(P):
        return add(*({''.join(sorted(k)):v} for k,v in P.items()))
    w2t={'':2,'x':-1,'xtt':1}
    assert comm(add(mul(w2t,w2t),{'xtt':-8,'xxtt':4}))==comm(
        mul(add(w2t,{'xtt':-2}),add(w2t,{'xtt':-2})))
    print('Ordinary measurement clipping identity passed as a commuting polynomial')

def dyadic():
    from math import gcd
    assert 4<Q(109,100)**17
    assert 1+Q(1,11**3)<Q(1001,1000)
    assert Q(1,11**13)<Q(211,1000)**20
    assert Q(109,100)*Q(1001,1000)*Q(211,1000)<Q(231,1000)
    for P,B,K in [(2*(256*11**3+1),37072197500,24100000001),
                  (188*4-72,37003900,24100001)]:
        b=4*P+Q(3,4)
        assert B==17*100*(8*b+1)
        assert K>=12 and gcd(6,K)==1 and Q(K,B)>Q(13,20)
        g=Q(231,1000)
        assert 2*(2+Q(1,K))*g+g*g<1
    print('Both dyadic sufficient thresholds verified by integer powers and rational arithmetic')

if __name__=='__main__':
    dyadic()
    check_defects()
    complement()
    bell_derivative()
    clipping()
