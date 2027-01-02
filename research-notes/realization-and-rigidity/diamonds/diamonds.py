#!/usr/bin/env python3
"""Exact arithmetic checks for Diamonds.tex. Standard library only."""
from fractions import Fraction as F
from itertools import product
from math import comb, isqrt
from random import Random

rng = Random(458021)
Z = (F(0),F(0))
def add(a,b):
    return tuple(x+y for x,y in zip(a,b))
def sub(a,b):
    return tuple(x-y for x,y in zip(a,b))
def mul(t,a):
    return tuple(t*x for x in a)
def dot(a,b):
    return sum(x*y for x,y in zip(a,b))
def norm2(a):
    return dot(a,a)
def vsum(rows):
    out = Z
    for v in rows:
        out = add(out,v)
    return out
def sign(i,h):
    return 1 if i<=h else -1
def probs(d):
    x = [rng.randint(1,6) for _ in range(d)]
    return tuple(F(a,sum(x)) for a in x)
def unit():
    a,b = rng.randint(-7,7),rng.randint(1,8)
    return (F(a*a-b*b,a*a+b*b),F(2*a*b,a*a+b*b))

# Arbitrary plane polygons. The two paths, even when crossing, can
# be represented by the same-letter signed sum in equation (8).
identity = 0
for d in range(2,10):
    for _ in range(50):
        p = probs(d)
        X = [tuple(F(rng.randint(-6,6)) for j in range(2)) for i in range(2*d)]
        u,v = X[:d+1],[X[0]]+X[:d-1:-1]
        A = [mul(1/p[i],sub(u[i+1],u[i])) for i in range(d)]
        B = [mul(1/p[i],sub(v[d-i],v[d-i-1])) for i in range(d)]
        for h in range(d):
            chord = sub(u[h+1],v[d-h-1])
            weighted = vsum(mul(p[i]*sign(i,h)/2,add(A[i],B[i])) for i in range(d))
            assert chord == weighted
            identity += 1
print('Antipodal and horizontal vector identities:',identity)

# Verify the lower construction using arbitrary strategies and arbitrary
# terminal winners and rational unit mass directions. This checks exact
# vertex reconstruction and the telescoping projected payoff identity.
def check_placement(p,w,k,s,full=False):
    d = len(p)
    assert sum(p) == sum(w) == 1 and len(w)==d-1 and min(p+w)>0
    letters, cuts, colors = range(d),range(d-1),range(s)
    levels = [list(product(letters,repeat=j)) for j in range(k+1)]
    words = levels[k]
    if full:
        assert len(words) == s
    initial = [(F(1),F(0)) if full else unit() for _ in colors]
    r,Y,controls,prob = {},{():initial},{},{():F(1)}
    for j in range(k):
        for h in levels[j]:
            g = [[mul(sign(words[a][j],l),initial[a]) if full else unit()
                  for l in cuts] for a in colors]
            controls[h] = g
            for i in letters:
                q = h+(i,)
                prob[q] = prob[h]*p[i]
                Y[q] = [add(Y[h][a],vsum(mul(sign(i,l)*w[l],g[a][l])
                                                 for l in cuts)) for a in colors]
    total = F(0)
    for h in words:
        winner = max(colors,key=lambda a:norm2(Y[h][a]))
        z = [Z]*s
        z[winner] = initial[winner] if full else unit()
        if full:
            assert words[winner]==h
            assert norm2(Y[h][winner]) == (k+1)**2
            assert all(norm2(Y[h][a]) < (k+1)**2 for a in colors if a!=winner)
        r[h] = z
        total += prob[h]*dot(Y[h][winner],z[winner])
    if full:
        assert total==k+1
    for j in range(k-1,-1,-1):
        for h in levels[j]:
            r[h] = [vsum(mul(p[i],r[h+(i,)][a]) for i in letters) for a in colors]
    objective = sum(dot(initial[a],r[()][a]) for a in colors)
    stack = [((), [Z]*s, r[()])]
    leaves = 0
    while stack:
        h, x, y = stack.pop()
        j = len(h)
        assert [sub(y[a],x[a]) for a in colors]==[mul(prob[h],v) for v in r[h]]
        if j==k:
            assert sorted(norm2(sub(y[a],x[a])) for a in colors)==[0]*(s-1)+[prob[h]**2]
            leaves += 1
            continue
        U,V = [x],[x]
        for path,indices in [(U,letters),(V,reversed(letters))]:
            for i in indices:
                c = h+(i,)
                nxt = [add(path[-1][a],mul(prob[c],r[c][a])) for a in colors]
                stack.append((c,path[-1],nxt))
                path.append(nxt)
        assert U[-1]==V[-1]==y
        for l in cuts:
            for a in colors:
                chord = sub(U[l+1][a],V[d-l-1][a])
                z = controls[h][a][l]
                assert norm2(z)==1
                objective += w[l]*dot(z,chord)/2**j
                if full:
                    assert dot(z,chord)>=0 and dot(z,chord)**2==norm2(chord)
    assert objective == total
    assert leaves == (2*d)**k
    return leaves

placements = leaves = 0
for d in range(2,6):
    for k in range(1,4):
        for s in [1,3]:
            leaves += check_placement(probs(d),probs(d-1),k,s)
            placements += 1
        if d**k<=30:
            leaves += check_placement(probs(d),probs(d-1),k,d**k,full=True)
            placements += 1
print('Checked plane reconstructions:',placements,'placements,',leaves,'supply edges.')

# At depth two, a subset with a,b marked leaves below the two first
# branches has exact unnormalized value sqrt((a²+b²)(4+#two))+#one.
# The Cauchy-bound allocation of squared radii is feasible in each case.
def sqrt_bounds(n,bits=100):
    n = F(n)
    v = 2**bits
    t = isqrt(n.numerator*v*v//n.denominator)
    out = F(t,v),F(t+1,v)
    assert out[0]**2 <= n < out[1]**2
    return out

def subset(a,b):
    if a+b==0:
        return (F(0),F(0))
    n = a*a+b*b
    r = 4+(a==2)+(b==2)
    u,v = (F(c*c*r,n)-(c==2) for c in (a,b))
    assert min(u,v)>=0 and u+v==4
    return tuple(z+(a==1)+(b==1) for z in sqrt_bounds(n*r))

bestpairs = [(3,0,1),(2,1,1),(2,2,F(1,2)),(0,3,1)]
for s,(q,u,scale) in enumerate(bestpairs,1):
    bounds = []
    for assignment in product(range(s),repeat=4):
        values = [subset(assignment[:2].count(i),assignment[2:].count(i)) for i in range(s)]
        bounds.append(tuple(sum(t[b] for t in values)/4 for b in [0,1]))
    opt = tuple(max(t[j] for t in bounds) for j in [0,1])
    target = tuple(u+scale*r for r in sqrt_bounds(q))
    assert max(opt[0],target[0])<=min(opt[1],target[1])
    print('Depth two, support',s,'exact optimum in',*(str(z) for z in opt))

# Exact third positive moment bound and walk maximum expectations.
def walk_bounds(N,s):
    count = {m: (2 if m else 1)*comb(N,(N-m)//2) for m in range(N%2,N+1,2)}
    assert sum(count.values())==2**N
    cumulative = 0
    lower = F(0)
    for m in count:
        t = cumulative + count[m]
        lower += F(m*(t**s-cumulative**s),2**(N*s))
        cumulative = t
    assert lower <= N
    for h in count:
        third = F(sum(v*max(0,m-h)**3 for m,v in count.items()),2**N)
        assert max(0,lower-h)**3 <= s*third
        if s==2**(N-1):
            assert (N-h)**3 <= s*third
    return lower

walksamples = 0
for N in range(1,36):
    for s in [1,2,4,11,23]+([2**(N-1)] if N<=10 else []):
        x = walk_bounds(N,s)
        if s==1:
            assert x*x<=N
        walksamples += 1
print('Exact walk comparisons:',walksamples)
print('These are finite checks. The universal and spectral arguments are in the paper.')
