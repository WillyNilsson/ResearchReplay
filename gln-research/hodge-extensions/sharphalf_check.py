"""Finite exact checks by solving the approximation systems over small fields."""
from functools import lru_cache
from itertools import product
from random import Random


def consistent(rows, p):
    pivots = {}
    for row in rows:
        row = list(row)
        for i in range(len(row) - 1):
            if row[i] % p == 0:
                continue
            if i not in pivots:
                inv = pow(row[i], -1, p)
                pivots[i] = [(x * inv) % p for x in row]
                break
            row = [(a - row[i] * b) % p for a, b in zip(row, pivots[i])]
        else:
            if row[-1] % p != 0:
                return False
    return True


@lru_cache(maxsize=300000)
def complexity(w,p):
    for l in range(len(w)+1):
        rows = [tuple(w[i-a] for a in range(1,l+1)) + (-w[i],) for i in range(l,len(w))]
        if consistent(rows,p):
            return l
    raise AssertionError


def direct_count(w,p):
    n=len(w)
    w=(0,)+w
    fails=0
    for a in range(n):
        for b in range(n):
            rows=[tuple(w[i-j] for j in range(1,min(a,b)+1))+(-w[i],)
                  for i in range(max(a,b)+1,n+1)]
            fails += not consistent(rows,p)
    return fails


def profile(w,p):
    n=len(w)
    lengths = [complexity(w[j:],p) for j in range(n+1)]
    values = [2*l-(n-j) for j,l in enumerate(lengths)]
    assert values[-1]==0
    assert all(abs(values[i+1]-values[i])==1 for i in range(n))
    count=2*sum(lengths)-lengths[0]
    D=-sum(values)
    S=sum(x*x for x in values)
    T=sum(x**3 for x in values)
    B=D**2+2*T-(n-3)*S
    assert D==n*(n+1)//2-count-lengths[0]
    if 16*max(map(abs, values)) <= 7*n:
        assert 32*B>=-53*n*S
        H=-min(values)
        assert 8*sum((H-q)*q*q for q in range(1,H+1))*3==2*(H**4-H**2)
        assert 3*(32*D**2+64*T+21*n*S)>=-16*H**2
    return lengths,values,count,D,S,T,B


def check_transition(w,p,direct=True):
    n=len(w)-1
    ls,x,count,D,S,T,B=profile(w[:-1],p)
    ll,y,total,d,s,t,b=profile(w,p)
    if direct:
        assert total==direct_count(w,p)
    flips=[]
    for j in range(n+1):
        if ll[j] > ls[j]:
            assert ll[j]+ls[j]==n-j+1
            assert y[j]==1-x[j]>0
            flips.append(y[j])
        else:
            assert ll[j]==ls[j] and y[j]==x[j]-1
    J=2*sum(flips)
    V=sum(q**3 for q in flips)
    assert 4*V<=J**2
    assert d-D==n+1-J
    assert s-S==2*D+n+1
    assert t-T==-3*S-3*D-(n+1)+2*V
    assert b-B+7*S-(n+1)+2*d*J==4*V-J**2<=0
    return total


if __name__=="__main__":
    rng=Random(2156532)
    for p,nmax in [(2,11),(3,7),(5,5)]:
        cnt=0
        for n in range(1,nmax+1):
            for w in product(range(p),repeat=n):
                check_transition(w,p)
                cnt+=1
        print(f"F_{p}: all {cnt} nonempty words through length {nmax} passed")
    for p in (2,3,7,101):
        for _ in range(30):
            w=tuple(rng.randrange(p) for _ in range(24))
            check_transition(w,p)
        print(f"F_{p}: 30 random words of length 24 passed")
    for n in range(1,85):
        w=tuple(int(i & (i-1)==0) for i in range(1,n+1))
        count=check_transition(w,2,False)
        assert count==n%2+3*sum(4**(i-1) for i in range(1,n.bit_length()) if n & (1<<i))
    print("Catalan F_2: all transitions through 84 agree with the exact digit formula")
