#!/usr/bin/env python3
"""Exact finite checks for the near-full regime of Diamonds.tex."""
from fractions import Fraction as F
from itertools import product
from math import comb

def sign(x):
    return int(x>0)-int(x<0)

def radical_sign(a,b,c):
    """Sign of a + b sqrt(c) with all three inputs rational."""
    assert c>=0
    if not b or not c:
        return sign(a)
    if a*b>=0:
        return sign(b)
    return sign(a)*sign(a*a-b*b*c)

def pair_at_most(A,B,C,D):
    """Check sqrt(A)+sqrt(B) <= sqrt(C)+D by two squarings."""
    assert min(A,B,C)>=0
    if radical_sign(D,1,C)<0:
        return False
    a,b = C+D*D-A-B,2*D
    if radical_sign(a,b,C)<0:
        return False
    return radical_sign(a*a+b*b*C-4*A*B, 2*a*b, C)>=0

def choices(j,x):
    """All candidates sqrt(A)-B for f_j(sqrt(x))."""
    return ((0,0),(x,j-1),(4*(x+1),2*j))

def check_branch(j,t,b):
    # t is a radius, b is a feasible dot product.
    assert 0<=t<=j+1 and abs(b)<=t
    p,q = t*t+1+2*b,t*t+1-2*b
    parent = choices(j,t*t) if j>=1 else ((9,0),)
    for (a,e),(c,g) in product(choices(j+1,p),choices(j+1,q)):
        assert any(pair_at_most(a,c,A,e+g-B) for A,B in parent),(j,t,b,a,e,c,g)

for m in range(65):
    check_branch(0,1,F(m-32,32))
count = 65
for j in range(1,17):
    for i in range(21):
        for h in range(11):
            t = F(i*(j+1),20)
            b = F(h,10)*t
            check_branch(j,t,b)
            count += 1
print('Three-word comparison: all nine term pairs at',count,'nodes.')
# Critical estimates used in the proof for t<=4 and t>=4.
for t in range(2,5):
    assert pair_at_most(10*t*t+15,0,4*(t*t+1),t+1)
assert 5*(4-1)**2 > 2*4**2+3
assert 10*4-10 > 4*4

def add(x,y):
    # Quadratic arithmetic in Q(sqrt(2)).
    return (x[0]+y[0],x[1]+y[1])

def scale(t,x):
    return (t*x[0],t*x[1])

def cmp(x,y):
    return radical_sign(x[0]-y[0],x[1]-y[1],2)

alpha = (4,-2)
beta = (-1,2)
zero = (0,0)
two = (2,0)
def Q(l):
    return {zero:zero,alpha:alpha,beta:add(scale(2,beta),scale(-1,alpha)),two:(3,0)}[l]
def dual(M,s):
    options = [add(scale(M,l),scale(-s,Q(l))) for l in [zero,alpha,beta,two]]
    out = zero
    for v in options:
        if cmp(v,out)>0:
            out = v
    return out

# Exhaust every support cardinality in the exact interval. The count of
# unused leaves in each branch matches the singleton sides and pairs.
supports = 0
for k in range(1,12):
    M = 2**k
    for s in range((M+2)//3,M+1):
        if 2*s >= M:
            pairs,triples,single = M-s,0,2*s-M
            assert pairs <= M//2
        else:
            pairs,triples,single = 3*s-M,M-2*s,0
            assert triples%2==0 and triples//2 <= M//4
            assert M//2-triples == triples//2+pairs
        assert min(single,pairs,triples)>=0 and pairs+triples+single==s
        assert 2*pairs+3*triples+single==M
        cost = add(scale(pairs,alpha),(3*triples,0))
        assert cost == dual(M,s),(k,s,cost,dual(M,s))
        supports+=1
print('Exact interval: all',supports,'support counts up to depth eleven.')

# Exhaust all unordered partitions at depth three. Compare the dual
# lower bound with the simple deficit certificates per color.
def partitions(words):
    if not words:
        yield []
        return
    first = words[0]
    for small in partitions(words[1:]):
        yield [[first]]+small
        for i in range(len(small)):
            yield small[:i]+[[first]+small[i]]+small[i+1:]

M = 8
count = 0
equal = set()
for part in partitions(list(range(M))):
    cost = zero
    can_realize = True
    for group in part:
        n = len(group)
        if n==1:
            continue
        if n==2:
            cost = add(cost,alpha)
            can_realize &= len({x//4 for x in group})==2
        else:
            cost = add(cost,(2*n-3,0))
            can_realize &= n==3 and len({x//2 for x in group})==3
    target = dual(M,len(part))
    assert cmp(cost,target)>=0
    if can_realize and cmp(cost,target)==0:
        equal.add(len(part))
    count+=1
assert count==4140 and equal==set(range(3,9))
print('Depth three: all 4140 winner partitions checked, equality examples found for s=3,...,8.')

# Verify conditional excess inequality (the supermartingale step)
# on a finite grid. Exact combinatorics only.
excess = 0
for k in (64,128,256):
    for r in (0,1,3,k//16):
        for lam in (0,F(1,2),1,F(7,4),2):
            h = k+1-2*r-lam
            for inv in (1,5,10):
                # eta=1/(2*inv)
                A = 10+inv
                for j in range(A-1,k):
                    m = k-j-1
                    for x in set((F(A-1),F(A+j,2),F(j+1),F(j+2))):
                        assert A-1<=x<=j+2
                        if x+m<=h:
                            continue
                        bound = x-inv
                        if m<=h-inv:
                            assert x+m-h<=bound
                        else:
                            assert h-x>=F(m,2)
                            total,mass = F(0),0
                            for errors in range(m+1):
                                e = x+m-2*errors-h
                                if e<=0:
                                    break
                                p = comb(m,errors)
                                mass += p
                                total += p*e
                            assert 0<total<6*mass and total<=bound*mass
                        excess += 1
print('Conditional positive-excess bounds:',excess,'nonempty cases.')
print('These are finite checks. The universal and limiting arguments are in the paper.')
