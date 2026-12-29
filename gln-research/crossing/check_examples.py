#!/usr/bin/env python3
"""Exact finite diagnostics for the crossing note, Python 3, no dependencies.
These tests do not establish any asymptotic or external spectral theorem.
"""
from fractions import Fraction as F
from itertools import product
from math import ceil, floor, prod
from random import Random

def require(test, *args):
    if not test:
        raise AssertionError(args)

def support_test():
    count = 0
    for h in range(23):
        for v in range(h+1):
            for p, q in product(range(h+1), repeat=2):
                if (p+q)**2+(p-q)**2 > h*h+v*v or abs(p-q)>v:
                    continue
                for a, b in product(range(7), repeat=2):
                    # Compare without taking a square root.
                    left = max(0, 2*(a*p+b*q) - (a+b)*(h-v))
                    require(left**2 <= 4*(a*a+b*b)*v*v, h,v,p,q,a,b)
                    count += 1
    print("Weighted support inequality, exact tuples:",count)
    # The rank-cut test passes for each of these. Only one passes the square test.
    for eta, expected in [(F(0),False),(F(12132,100000),False),(F(12133,100000),True)]:
        require(1-eta <= 1+eta)
        require((2*(1-eta)**2 <= (1+2*eta)**2) == expected)
    # Independent separation in the other direction. A=D=1, s=0, a=0, b=2.
    require(2 <= (0+0+2)**2 and 1>0+min(0,2))
    print("Cut vs square witnesses and rational threshold brackets: OK")

def rounding_test():
    # A signed rational representation with negative and large coefficients.
    rng=Random(20261229)
    runs=0
    for case in range(25):
        n=4
        ys=[[rng.randrange(-5,6) for _ in range(n)] for _ in range(n)]
        coeff=[F(rng.randrange(-20000,20001),rng.randrange(2,31)) for _ in range(n)]
        eps=F(1,512)
        vs=[[y+eps*F(rng.randrange(-17,18),17) for y in row] for row in ys]
        x=[sum(coeff[i]*ys[i][j] for i in range(n)) for j in range(n)]
        exp=F(0); mass=F(0)
        for bits in product(range(2),repeat=n):
            f=[c-floor(c) for c in coeff]
            k=[floor(c)+b for c,b in zip(coeff,bits)]
            prob=prod(t if b else 1-t for t,b in zip(f,bits))
            err=[x[j]-sum(k[i]*ys[i][j] + (coeff[i]-k[i])*vs[i][j]
                          for i in range(n)) for j in range(n)]
            exp+=prob*sum(t*t for t in err)
            mass+=prob
            runs+=1
        require(mass==1 and 4*exp <= n*n*eps**2)
    print("Rational rounding, complete outcome checks:", runs)

def allocation_test():
    count=0
    for m,k in product(range(1,9),repeat=2):
        for j in range(10):
            s=F(j,5)
            limit=ceil(s*m)
            for i in range(7*j+1):
                theta=F(i,35)
                take=ceil(theta*m*k)
                parts=[]
                left=take
                for _ in range(k):
                    parts.append(min(left,limit))
                    left-=parts[-1]
                require(left==0)
                require(sum(parts)>=theta*m*k)
                require(sum(limit-t for t in parts)+k >= (s-theta)*m*k)
                count+=1
    print("Direct-sum block allocation with slack:",count)

# Edges 0,1,2,3 go round the cycle. Edges 4,5 are diagonals.
# Each corner receives only its incident labels, in the order shown.
ports=((3,0,4),(0,1,5),(1,2,4),(2,3,5))
def contract(shape, tables):
    out=[0]*16
    for internal in product(*(range(d) for d in shape)):
        labels=[tuple(internal[j] for j in edges) for edges in ports]
        col=[[tab.get((x,)+arg,0) for x in range(2)] for tab,arg in zip(tables,labels)]
        if any(c==[0,0] for c in col): continue
        for position,local in enumerate(product(*col)):
            out[position]+=prod(local)
    return out

def make_tables(shape,rng):
    return [{x:rng.choice([-3,-2,-1,0,1,2,3])
              for x in product(range(2),*(range(shape[i]) for i in edge))}
              for edge in ports]

def split_tree_test():
    rng=Random(113)
    shapes=[(2,1,2,1,2,1),(1,2,1,2,1,2),(2,1,2,1,1,1)]
    tables=[make_tables(dim,rng) for dim in shapes]
    target=[sum(col) for col in zip(*(contract(s,t) for s,t in zip(shapes,tables)))]
    large=tuple(map(max,zip(*shapes)))
    shape=tuple(n*(len(shapes) if j<3 else 1) for j,n in enumerate(large))
    combined=[{} for _ in range(4)]
    for label,local in enumerate(tables):
        for i,tab in enumerate(local):
            for (x,*e),value in tab.items():
                tags=tuple(v+label*large[j] if j<3 else v for j,v in zip(ports[i],e))
                combined[i][(x,)+tags]=value
    got=contract(shape,combined)
    require(any(target) and got==target)
    print("Three heterogeneous summands, spanning-tree labels: all 16 output entries agree")

def digit_counter_test():
    rng=Random(9973)
    shape=(2,1,1,1,1,1)
    tables=make_tables(shape,rng)
    target=contract(shape,tables)
    # digits 0,1 in each of two sign channels. Counter belongs to the outgoing
    # edge, receiver ignores it. Contract each resulting Boolean network.
    channels=list(product([-1,1],range(2)))
    newshape=tuple(d*(2 if j<4 else 1) for j,d in enumerate(shape))
    variants=[{} for _ in range(4)]
    for i,tab in enumerate(tables):
        for sign,pos in channels:
            bit={}
            for (x,l,r,d),val in tab.items():
                digit=(max(0,sign*val)>>pos)&1
                for forgotten in range(2):
                    for counter in range(2):
                        bit[(x,2*l+forgotten,2*r+counter,d)]=int(counter<digit)
            variants[i][(sign,pos)]=bit
    out=[0]*16
    for choices in product(channels,repeat=4):
        coeff=prod(s*(1<<j) for s,j in choices)
        parts=contract(newshape,[variants[i][c] for i,c in enumerate(choices)])
        out=[a+coeff*b for a,b in zip(out,parts)]
    require(any(target) and out==target)
    print("256 signed digit combinations with Boolean counters: all 16 output entries agree")
if __name__=="__main__":
    support_test()
    rounding_test()
    allocation_test()
    split_tree_test()
    digit_counter_test()
