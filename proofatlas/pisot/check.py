"""Reproduce the finite calculations in the window-boundary paper.

Python 3.10+ standard library only. Integer matrices, rational interval
comparisons, and Newton identities. Decimal logs are for display only.
"""
from collections import Counter
from decimal import Decimal as Dec, getcontext
from fractions import Fraction as F
from functools import lru_cache

getcontext().prec = 42

def evaluate(p, x):
    s = 0
    for a in p:
        s = s*x + a
    return s

def isolate(p, lo, hi, largest=True):
    # The polynomial crosses zero in this interval. Positive Taylor
    # coefficients at hi certify that it never vanishes to its right.
    lo, hi = F(lo), F(hi)
    sign = 1 if evaluate(p,hi)>0 else -1
    assert sign*evaluate(p,lo)<0 and sign*evaluate(p,hi)>0
    for _ in range(125):
        mid = (lo+hi)/2
        if sign*evaluate(p,mid)>0:
            hi=mid
        else:
            lo=mid
    if largest:
        q = p
        while q:
            assert evaluate(q,hi)>0
            q = [c*(len(q)-i-1) for i,c in enumerate(q[:-1])]
    return lo,hi

def characteristic(rows):
    # Compute tr(A^j) one step at a time using sparse integer rows.
    n=len(rows)
    power=[[int(i==j) for j in range(n)] for i in range(n)]
    traces=[n]
    coeff=[1]
    for k in range(1,n+1):
        next_rows=[]
        for r in rows:
            v=[0]*n
            for j in r:
                v=[a+b for a,b in zip(v,power[j])]
            next_rows.append(v)
        power=next_rows
        traces.append(sum(x[i] for i,x in enumerate(power)))
        q,rem=divmod(-sum(coeff[i]*traces[k-i] for i in range(k)),k)
        assert not rem
        coeff.append(q)
    return coeff

def multiply(p,q):
    r=[0]*(len(p)+len(q)-1)
    for i,a in enumerate(p):
        for j,b in enumerate(q):
            r[i+j]+=a*b
    return r

def decimal(pair):
    z=sum(pair)/2
    return Dec(z.numerator)/Dec(z.denominator)

def sub(u,v):
    return tuple(a-b for a,b in zip(u,v))

def add(u,v):
    return tuple(a+b for a,b in zip(u,v))

def case(name, sigma, left, poly, factor, other, zeros, small, expected):
    d=len(sigma)
    z0=(0,)*d
    steps=tuple(tuple(int(i==j) for j in range(d)) for i in range(d))
    M=[[w.count(i) for w in sigma] for i in range(d)]
    assert characteristic(sigma)==poly  # rows of transposed incidence
    for j,w in enumerate(sigma):
        v=[sum(left[i][k] for i in w) for k in range(d)]
        # Components of left are listed in ascending powers of beta.
        q=[0]+list(left[j])
        for k,t in enumerate(reversed(poly)):
            q[k]-=left[j][-1]*t
        assert q==v+[0]
    br=isolate(poly,*((2,3) if name=='plane' else (F(3,2),2)))
    t=decimal(br)
    def inflate(v):
        return tuple(sum(a*b for a,b in zip(r,v)) for r in M)
    @lru_cache(None)
    def sign(v):
        if v==z0:
            return 0
        p=[sum(a*b for a,b in zip(v,col)) for col in zip(*left)]
        # Enclose sum p[j]*beta^j by rational interval arithmetic.
        a=sum(c*(br[0] if c>0 else br[1])**k for k,c in enumerate(p))
        b=sum(c*(br[1] if c>0 else br[0])**k for k,c in enumerate(p))
        assert a>0 or b<0, 'Root interval insufficient'
        return 1 if a>0 else -1
    def path(w,pos=z0):
        for i in w:
            yield pos,i
            pos=add(pos,steps[i])
    def overlaps(a,b,offset=z0):
        for u,i in path(a):
            for v,j in path(b,offset):
                diff=sub(v,u)
                if sign(sub(diff,steps[i]))>=0 or sign(add(diff,steps[j]))<=0:
                    continue
                if i!=j or diff!=z0:
                    yield i,j,diff
    def flip(s):
        i,j,h=s
        return j,i,sub(z0,h)
    def key(s):
        i,j,h=s
        return flip(s) if sign(h)<0 or (h==z0 and i>j) else s
    def children(s):
        i,j,h=s
        return list(overlaps(sigma[i],sigma[j],inflate(h)))
    a,b=(0,1),(1,0)
    roots=list(overlaps(a,b))
    full=list(dict.fromkeys(roots+[flip(s) for s in roots]))
    seen=set(full)
    for s in full:
        for c in children(s):
            if c not in seen:
                seen.add(c)
                full.append(c)
    reps=list(dict.fromkeys(map(key,full)))
    index={s:i for i,s in enumerate(reps)}
    assert len(full)==2*len(reps)
    rows=[]
    for s in reps:
        out=[index[key(c)] for c in children(s)]
        assert Counter(out)==Counter(index[key(c)] for c in children(flip(s)))
        rows.append(out)
    P=characteristic(rows)
    assert P==multiply(factor,other)+[0]*zeros
    lam=decimal(isolate(P,F(expected)-F(1,10**11),F(expected)+F(1,10**11)))
    r=(1/lam if name=='plane' else
       1/t.sqrt() if name=='control' else decimal(isolate(poly,*small,largest=False)))
    dim=d-1-(t/lam).ln()/(1/r).ln()
    print(name, '| oriented',len(full),'| quotient',len(reps))
    print('charpoly descending',P)
    print(f'inflation {t:.18f}   discrepancy {lam:.18f}   min radius {r:.18f}')
    print(f'dimension formula {dim:.16f}')
    if name=='plane':
        for k,(s,out) in enumerate(zip(reps,rows)):
            print('row',k+1,s,'->',[x+1 for x in out])
    counts=Counter(index[key(s)] for s in roots)
    print('depth  pairs  unmatched in first word')
    for n in range(15):
        # Separate direct two-pointer sweep. No graph transitions.
        A,B=list(path(a)),list(path(b))
        i=j=pairs=0
        while i<len(A) and j<len(B):
            u,h=A[i]
            v,k=B[j]
            pairs+=A[i]!=B[j]
            cmp=sign(sub(add(u,steps[h]),add(v,steps[k])))
            i+=cmp<=0
            j+=cmp>=0
        assert i==len(A) and j==len(B)
        assert pairs==sum(counts.values())
        print(n,pairs,len(set(A)-set(B)))
        next_counts=Counter()
        for i,mult in counts.items():
            for child in rows[i]:
                next_counts[child]+=mult
        counts=next_counts
        a,b=(tuple(ch for i in w for ch in sigma[i]) for w in (a,b))
    return dim

if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Run this replay without Python optimization.")
    d1=case('plane', ((2,0,1),(1,0),(0,)), ((0,-1,1),(0,1,0),(-1,1,0)),
            [1,-2,-1,1],[1,-1,-2,1],[1,0,-1],6,None,'1.801937735805')
    assert abs(d1-Dec('1.625168404100764'))<Dec('1e-15')
    d2=case('control', ((0,1),(0,2),(0,)), ((1,0,0),(-1,1,0),(-1,-1,1)),
            [1,-1,-1,-1],[1,0,0,-2,-1],[1],10,None,'1.395336994467')
    assert abs(d2-Dec('1.09336416428'))<Dec('1e-10')
    P28=[1,-2,1,0,0,-6,2,0,6,-2,11,1,8,0,-14,-12,-5,9,14,8,-1,-13,4,-1,0,-1,1,-2,1]
    d3=case('tent', ((2,),(3,),(0,3),(0,3,1)), ((0,-1,-1,1),(0,1,0,0),
            (-1,0,1,0),(0,0,1,0)), [1,-1,-2,0,1],P28,[1,0,0,0,0,0,0,-1],39,
            (F(67,100),F(68,100)),'1.770332787796')
    assert abs(d3-Dec('2.815999512355468'))<Dec('1e-15')
    print("All finite overlap checks passed.")
