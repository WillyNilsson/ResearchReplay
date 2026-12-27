"""Finite checks for the lattice coloring constructions. Python 3.10+.

This code uses only the standard library. The Hamming-graph checks
examine all bit strings at each height. The torus checks examine all
lattice points up to periodicity and all length-at-most-two steps.
"""

from itertools import combinations, product

def leaf(b, height, opposite=False):
    """Midpoints have stored indices 1 through 2**height-1."""
    lo, hi = 0, 1 << height
    while lo+1 < hi:
        mid=(lo+hi)//2
        if bool(b[mid]) != opposite:
            lo=mid
        else:
            hi=mid
    return lo

def ternary(height):
    step=1
    while step<height:
        for pivot in range(3):
            yield tuple("R" if (d//step)%3 < pivot else
                        "K" if (d//step)%3 > pivot else "S"
                        for d in range(height))
        step*=3
    if height==1:
        yield ("S",)

def evaluate(b, test, lo=0, hi=None, depth=0):
    if hi is None:
        hi=1 << len(test)
    if lo+1 == hi:
        return 0
    i=(lo+hi)//2
    mode=test[depth]
    parity=b[i] if mode=="S" else 0
    if mode!="R" or not b[i]:
        parity ^= evaluate(b,test,lo,i,depth+1)
    if mode!="R" or b[i]:
        parity ^= evaluate(b,test,i,hi,depth+1)
    return parity

def check_tree(height):
    tests=list(ternary(height))
    n=(1<<height)-1
    rows=[]
    for mask in range(1<<n):
        b=[1]+[(mask>>j)&1 for j in range(n)]+[0]
        r=leaf(b,height)
        assert b[r] and not b[r+1]
        rows.append((r,tuple(evaluate(b,t) for t in tests)))
    checked=0
    for m,(r,c) in enumerate(rows):
        for size in (1,2):
            for positions in combinations(range(n),size):
                w=m^sum(1<<i for i in positions)
                if w>m:
                    r2,c2=rows[w]
                    assert c!=c2 or r==r2
                    checked+=1
    print(f"height {height}: {len(rows)} strings, {checked} pairs, {len(tests)} tests")

def four_colors(x):
    k=len(x)
    assert k==4
    T=2*(k+1)
    u=tuple(v%(2*T) for v in x)
    y=tuple(min(t,2*T-t) for t in u)
    b=[1]+[int(w<=2*i) for i,w in enumerate(sorted(y),1)]+[0]
    c=leaf(b,2,opposite=bool(b[4]))
    r=4 if b[4] else c
    assert b[r] and not b[r+1]
    near=tuple(t<=2*r for t in y)
    assert all(lo or t>=2*r+3 for t,lo in zip(y,near))
    center=tuple(v-t+(0 if t<=T else 2*T) if lo else v-t+T
                 for v,t,lo in zip(x,u,near))
    assert all(abs(v-a)<=T for v,a in zip(x,center))
    return c,r,center

def check_lattice():
    k=4
    P=4*(k+1)
    states={x:four_colors(x) for x in product(range(P), repeat=k)}
    # Take one of each pair of opposite steps.
    steps=[u for u in product(range(-2,3), repeat=k)
           if sum(map(abs,u))<=2 and u>(0,)*k]
    pairs=shared=0
    for x,(c,r,anchor) in states.items():
        for u in steps:
            y=tuple(a+d for a,d in zip(x,u))
            if y in states:
                c2,r2,anchor2=states[y]
            else:
                c2,r2,anchor2=four_colors(y)
            pairs+=1
            if c==c2:
                assert r==r2 and anchor==anchor2
                shared+=1
    print(f"rank four: period {P}, {len(states)} points, {pairs} edges, "
          f"{shared} monochromatic edges with common rank and center")

if __name__=="__main__":
    for h in range(1,5):
        check_tree(h)
    check_lattice()
