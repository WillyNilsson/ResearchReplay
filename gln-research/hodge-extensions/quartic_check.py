"""Exact interval certificates for cyclic product pencils."""
from fractions import Fraction as Q
from itertools import product, permutations
from collections import deque
from bisect import bisect_right

def fraction(r):
    return r-r.numerator//r.denominator

def model(p,q,sign):
    # A row (n,c) means residues n*t+c, with divisor orders n.
    x=((1,)*p+(-p,), (Q(0),)*(p+1))
    y=((sign,)*q+(-sign*q,), (Q(1,2),)*q+(-Q(q,2),))
    if sign<0:
        z=((-1,-1,2),(Q(0),)*3)
    elif q==4:
        z=((-2,-2,4),(Q(0),)*3)
    else:
        z=((-2,3,-1),(Q(0),Q(1,2),Q(1,2)))
    return (x,y,z)

def lists(row,t):
    n,c=row
    r=[fraction(m*t+b) for m,b in zip(n,c)]
    assert sum(n)==0 and all(0<x<1 for x in r)
    d=sum(r)-1
    assert d.denominator==1 and 0<=d<=len(n)-2
    d=int(d)
    u=sorted((1-x+l)/m for x,m in zip(r,n) if m>0 for l in range(m))
    b=sorted((x+l)/(-m) for x,m in zip(r,n) if m<0 for l in range(-m))
    assert len(u)==len(b)
    return u+[2]*d,[-1]*d+b,d

def contradiction(ts):
    start=(0,0,0)
    todo=deque([(start,[])])
    seen={start}
    while todo:
        k,path=todo.popleft()
        for i,j in permutations(range(3),2):
            nxt=bisect_right(ts[i][0],ts[j][1][k[j]])
            if nxt<=k[i]: continue
            step=path+[(j+1,i+1,nxt)]
            if nxt==len(ts[i][0]): return step
            h=tuple(nxt if z==i else k[z] for z in range(3))
            if h not in seen:
                todo.append((h,step))
                seen.add(h)
    raise AssertionError("A position survives")

def walls(rows):
    vals={Q(0),Q(1)}
    for n,c in rows:
        for m,b in zip(n,c):
            for ell in range(-2*abs(m)-8,2*abs(m)+9):
                x=(ell-b)/m
                if 0<x<1:vals.add(x)
    return sorted(vals)

def check(p,q,sign,wedge=False):
    params=model(p,q,sign)
    if wedge:
        params=(params[0],params[0],params[2])
    cuts=walls(params)
    print("wedge" if wedge else f"p={p},q={q},sign={sign}","walls",','.join(str(z) for z in cuts))
    for a,b in zip(cuts,cuts[1:]):
        t=(a+b)/2
        ts=[lists(row,t) for row in params]
        cand=list(product(*[range(len(z[0]))for z in ts]))
        surv=[k for k in cand if all(ts[i][0][k[i]]>ts[j][1][k[j]] for i,j in permutations(range(3),2))]
        if wedge:
            assert all(k[0]==k[1] for k in surv)
            print(a,b,'survivors',surv)
        else:
            assert not surv
            print(a,b,len(cand),' '.join(f'{a}{b}{k}' for a,b,k in contradiction(ts)))

if __name__=="__main__":
    for p,q in [(4,4),(4,3),(5,3),(6,3)]:
        for sign in [1,-1]:
            check(p,q,sign)
    check(4,4,-1,True)

