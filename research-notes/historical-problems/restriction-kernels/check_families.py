"""Finite checks for the pair of residual representations in families.tex."""
from itertools import product

I = (1, 0, 0, 1)
mat2 = list(product(range(2),repeat=4))

def det(A):
    a,b,c,d=A
    return a*d-b*c

def mul(A,B,n=2):
    a,b,c,d=A
    e,f,g,h=B
    return ((a*e+b*g)%n,(a*f+b*h)%n,(c*e+d*g)%n,(c*f+d*h)%n)

def red(A):
    return tuple(x%2 for x in A)

def image(A,v):
    a,b,c,d=A
    x,y=v
    return ((a*x+b*y)%2,(c*x+d*y)%2)

def inv(A):
    a,b,c,d=A
    return (d,b,c,a)  # determinant 1, modulo 2

gl = [x for x in mat2 if det(x)%2]
pairs = list(product(gl,repeat=2))
table = {(i,j):(mul(i[0],j[0]),mul(i[1],j[1])) for i in pairs for j in pairs}

def close(group,g):
    seen = set(group)
    todo = [g]
    while todo:
        a = todo.pop()
        if a in seen:
            continue
        seen.add(a)
        for b in list(seen):
            for c in table[a,b],table[b,a]:
                if c not in seen:
                    todo.append(c)
    return frozenset(seen)

def all_groups():
    unit = frozenset([(I,I)])
    seen = {unit}
    todo = [unit]
    while todo:
        G = todo.pop()
        yield G
        for g in pairs:
            if g not in G:
                H = close(G,g)
                if H not in seen:
                    todo.append(H)
                    seen.add(H)

def rank(rows):
    pivots = {}
    for x in rows:
        while x:
            col = x.bit_length()
            if col not in pivots:
                pivots[col] = x
                break
            x ^= pivots[col]
    return len(pivots)

def h1(G,d,action):
    # Unknown vector c_g for each g. Impose c_gh=c_g+g c_h.
    offsets = {g:i*d for i,g in enumerate(G)}
    cocycles = []
    boundaries = []
    for g in G:
        cols = [action(g,tuple(int(i==j) for i in range(d))) for j in range(d)]
        for i in range(d):
            act = sum(u[i]<<j for j,u in enumerate(cols))
            boundaries.append((1<<i)^act)
            for h in G:
                cocycles.append((1<<(offsets[table[g,h]]+i)) ^
                                (1<<(offsets[g]+i)) ^ (act<<offsets[h]))
    return len(G)*d-rank(cocycles)-rank(boundaries)

def hom(g,L):
    return mul(mul(g[1],L),inv(g[0]))

def source(g,v):
    return image(g[0],v)

n_group = n_irred = 0
for G in all_groups():
    n_group += 1
    assert h1(G,4,hom)==0
    if not any(all(source(g,v)==v for g in G) for v in [(0,1),(1,0),(1,1)]):
        n_irred += 1
        assert h1(G,2,source)==0
print("Subgroups of GL2(F2) x GL2(F2) with H1(Hom) = 0:", n_group)
print("Irreducible first projections with H1(source) = 0:", n_irred)

# All cyclic pairs modulo 4. Test vanishing on the residual kernel.
m4 = list(product(range(4),repeat=4))
lifts = {x:[y for y in m4 if red(y)==x] for x in mat2}
gl4 = [x for x in m4 if det(x)%2]
total = extends = 0
for A,B in product(gl4,repeat=2):
    a,b = red(A),red(B)
    S,T = A,B
    while red(S)!=I or red(T)!=I:
        S,T = mul(S,A,4),mul(T,B,4)
    for h in mat2:
        if mul(h,a)!=mul(b,h):
            continue
        total += 1
        lifted = any(mul(H,A,4)==mul(B,H,4) for H in lifts[h])
        assert lifted == (mul(h,S,4)==mul(T,h,4))
        extends += int(lifted)
print("Cyclic matrix-pair intertwiners tested at levels 2 and 4:", total)
print("Positive lifts:", extends, "negative lifts:", total-extends)
