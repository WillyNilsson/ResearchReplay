"""Small independent checks for variance.tex, with no numerical cutoffs in the proof.

Compare exact wall integration on a rational grid to the analytic covariance
formula. Also enumerate all five-point degree-fourteen rows at the stated
ordering of the embeddings, with one holomorphic dimension at the first.
"""
from fractions import Fraction as Q
from itertools import combinations_with_replacement
from math import gcd
from random import Random


def residue_average(a,N):
    b = N//gcd(a,N)
    p = 2
    n = b
    c = 1
    while p*p <= n:
        if n%p == 0:
            c *= -p
            while n%p == 0:
                n //= p
        p += 1
    if n > 1:
        c *= -n
    return Q(c,b*b)


def compare(N,phases,slopes):
    k = len(slopes)
    assert sum(phases)%N==sum(slopes)==0
    assert min(slopes)<0<max(slopes)
    assert all(a or n for a,n in zip(phases,slopes))
    units = [v for v in range(1,N+1) if gcd(v,N)==1]
    measured, predicted, mixed = Q(0), Q(0), Q(0)
    for v in units:
        walls = {Q(0),Q(1)}
        for a,n in zip(phases,slopes):
            if n:
                for j in range(abs(n)):
                    walls.add((Q(j,n)-Q(v*a,N*n))%1)
        w = sorted(walls)
        interior = 0
        for start,end in zip(w,w[1:]):
            q = (start+end)/2
            d = sum((Q(v*a,N)+q*n)%1 for a,n in zip(phases,slopes))-1
            assert d.denominator==1 and 0<=d<=k-2
            measured += 3*(2*d-k+2)**2*(end-start)
            if 0<d<k-2:
                interior += end-start
        assert interior>0
        mixed += interior
        predicted += 12*sum((Q(v*a,N)%1-Q(1,2)) for a,n in zip(phases,slopes) if not n)**2
    predicted /= len(units)
    measured /= len(units)
    mixed /= len(units)
    for a,l in zip(phases,slopes):
        for b,m in zip(phases,slopes):
            if l*m:
                g = gcd(l,m)
                predicted += Q(g*g,l*m)*residue_average((m*a-l*b)//g,N)
    assert measured==predicted,(N,phases,slopes,measured,predicted)
    assert predicted<=(15 if k==5 else Q(3,2)*(k-2)**2)
    assert mixed>=Q(1,2)
    return measured,mixed


if __name__=="__main__":
    found=[]
    for a in combinations_with_replacement(range(1,14),5):
        d = [sum(v*b%14 for b in a) for v in (1,9,11)]
        if d[0] == 28 and d[1] in (14,56) and d[2] in (14,56):
            found.append(a)
    assert found==[(2,5,5,5,11),(3,3,4,9,9),(5,5,5,5,8)]
    print("Primitive rank-three rows",found)
    for N,a,n in [
            (14,found[0],(-1,1,1,1,-2)), (14,found[1],(-2,-2,2,1,1)),
            (14,found[2],(1,1,1,1,-4)), (1,(0,)*5,(1,1,1,1,-4)),
            (6,(1,1,1,2,1),(1,1,1,-1,-2)),
            (6,(1,1,1,1,1,1),(0,0,0,0,1,-1)),
            (6,(1,1,1,1,1,1),(1,1,1,1,-2,-2))]:
        m,p = compare(N,a,n)
        print("N",N,"a",a,"n",n,"12 E[X²]",m,"P(mixed)",p)
    rng=Random(139479)
    ntests=0
    for N in (3,4,5,6,9,10,14,18,21):
        for k in range(5,11):
            for _ in range(3):
                while True:
                    a=[rng.randrange(N) for i in range(k-1)]
                    a.append(-sum(a)%N)
                    n=[rng.randint(-3,3) for i in range(k-1)]
                    n.append(-sum(n))
                    if any(n) and all(x or y for x,y in zip(a,n)):
                        break
                compare(N,a,n)
                ntests+=1
    print("Additional exact wall and second-moment checks",ntests)

