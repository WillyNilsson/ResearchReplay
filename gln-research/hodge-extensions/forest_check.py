"""Finite examples of joint level computations in forest.tex.
Pure Python with a fixed seed. No Hodge conjecture is checked here.
"""
from itertools import product
from math import gcd
from random import Random

rng = Random(251230)
def units(n):
    return [k for k in range(n) if gcd(n,k)==1]

def real(v,n):
    return min(v,n-v)

def fields():
    s = (5,8,12,7,9)
    global_states={tuple(g%n for n in s) for g in units(2520)}
    compatible={v for v in product(*(units(n) for n in s))
                if (v[1]-v[2])%4==0 and (v[2]-v[4])%3==0}
    assert global_states==compatible
    acts = {tuple(real(a,n) for a,n in zip(v,s)) for v in compatible}
    assert len(acts)==2**3*3**2
    print('compatible states',len(compatible),'real actions',len(acts))

def check(n,edges):
    # A vertex has every incident sign vector and its own private choice.
    # Restrict some local sign vectors in inversion-invariant pairs.
    incident = {v:[] for v in range(n)}
    for e,(v,w) in enumerate(edges):
        for j in [v,w]: incident[j].append(e)
    local=[]
    for v in range(n):
        S=list(product([-1,1],repeat=len(incident[v])))
        good={x for x in S if rng.randrange(3)!=0} or {S[0]}
        good |= {tuple(-a for a in x) for x in good}
        parity=rng.randrange(2)
        A={x:2*rng.randint(-6,7)+parity for x in good}
        # A_x + A_barx >= 0, as for upper and negative-lower endpoints.
        for x in sorted(A):
            y=tuple(-a for a in x)
            A[x]=max(A[x],-A[y])
        local.append(A)
    best=None
    for ss in product([-1,1],repeat=len(edges)):
        keys=[tuple(ss[e] for e in incident[v]) for v in range(n)]
        if all(keys[v] in local[v] for v in range(n)):
            z=sum(local[v][keys[v]] for v in range(n))
            best=z if best is None else max(best,z)
    assert best is not None
    t=[{} for v in range(n)]
    def val(v,x):
        return local[v][x]+sum(t[v].get(e,0)*b for e,b in zip(incident[v],x))
    left=set(range(len(edges)))
    while left:
        v=next(v for v in range(n) if len(left & set(incident[v]))==1)
        e,=left & set(incident[v])
        w,=set(edges[e])-{v}
        j=incident[v].index(e)
        def mx(z):
            return max(val(v,x) for x in local[v] if x[j]==z)
        diff=mx(-1)-mx(1)
        assert not diff%2
        t[v][e]=diff//2
        t[w][e]=-diff//2
        assert mx(-1)==mx(1)
        left.remove(e)
    levels=[max(val(v,x) for x in local[v]) for v in range(n)]
    assert min(levels)>=0 and sum(levels)==best

def cycle():
    signs=list(product([-1,1],repeat=2))
    assert {abs(x+y)+abs(x-y) for x,y in signs}=={2}
    def cost(a,b):
        return max(abs(x+y)+a*x+b*y for x,y in signs)+max(
            abs(x-y)-a*x-b*y for x,y in signs)
    assert min(cost(a,b) for a,b in product(range(-7,8),repeat=2))==4
    print('parallel-edge example, joint 2, separate 4')

if __name__=='__main__':
    fields()
    count=0
    for n in range(1,10):
        for _ in range(100):
            edges=[(rng.randrange(v),v) for v in range(1,n) if rng.randrange(6)!=0]
            check(n,edges)
            count+=1
    print('sampled forest instances',count)
    cycle()

