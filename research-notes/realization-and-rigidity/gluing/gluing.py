#!/usr/bin/env python3
"""Exact tests of the broken-line formula and the 3-by-3 SDP blocks in Gluing.tex."""
from fractions import Fraction as F
from itertools import combinations
from random import Random

rng = Random(117211)

def dot(x, y):
    return sum(a*b for a, b in zip(x,y))

def sub(x, y):
    return tuple(a-b for a,b in zip(x,y))

def mul(a,x):
    return tuple(a*b for b in x)

def norm2(x):
    return dot(x,x)

def distance2(x,y):
    return norm2(sub(x,y))

def det(A):
    if not A:
        return 1
    return sum((-1)**i * a * det([row[:i]+row[i+1:] for row in A[1:]]) for i,a in enumerate(A[0]))

def check_psd(A):
    n = len(A)
    assert all(A[i][j] == A[j][i] for i in range(n) for j in range(n))
    for k in range(1, n+1):
        for S in combinations(range(n), k):
            assert det([[A[i][j] for j in S] for i in S]) >= 0

def check_path(points, bags, seams, theta, dirs, value):
    """Primal and matching dual for the path from label 0 to the last label."""
    assert len(theta)+1 == len(bags) == len(dirs) and len(theta) == len(seams)
    assert all(0 <= t <= 1 for t in theta)
    W = []
    ranks = []
    for bag, e in zip(bags,dirs):
        assert norm2(e) <= 1
        assert len(bag) in (2,3)
        p0 = points[bag[0]]
        legs = [sub(points[i],p0) for i in bag[1:]]
        Q = [[F(norm2(x)+norm2(y)-distance2(x,y),2) for y in legs] for x in legs]
        w = [dot(x,e) for x in legs]
        check_psd(Q)
        check_psd([row+[a] for row,a in zip(Q,w)]+[w+[F(1)]])
        W.append((Q,w))
        ranks.append(len(Q) if det(Q)>0 else int(any(v>0 for row in Q for v in row)))
    def eval_chords(s, check=False):
        pts = [{0:F(1)}] + [{i:1-t,j:t} for (i,j), t in zip(seams,s)] + [{len(points)-1:F(1)}]
        out = 0
        for k, (bag,(Q,w)) in enumerate(zip(bags,W)):
            assert all(i in bag for i in pts[k]) and all(i in bag for i in pts[k+1])
            c = [pts[k+1].get(i,0)-pts[k].get(i,0) for i in bag]
            assert sum(c) == 0
            cQ = [dot(row,c[1:]) for row in Q]
            chord2 = dot(c[1:],cQ)
            gramless = -sum(c[a]*c[b]*distance2(points[bag[a]],points[bag[b]])
                            for a,b in combinations(range(len(bag)),2))
            assert chord2 == gramless >= 0
            term = dot(c[1:],w)
            assert term**2 <= chord2
            if check:
                assert term>=0 and term**2 == chord2
            out += term
        return out
    assert eval_chords(theta, True) == value
    zeros = [F(0)]*len(seams)
    l0 = eval_chords(zeros)
    slopes = []
    for i in range(len(zeros)):
        one = list(zeros)
        one[i] = F(1)
        slopes.append(eval_chords(one)-l0)
    assert l0 + dot(slopes,theta) == value
    assert l0 + sum(min(0,k) for k in slopes) == value
    # In a short path check every corner of the entire box separately.
    if len(seams)<=4:
        assert min(eval_chords([(mask>>i)&1 for i in range(len(seams))])
                   for mask in range(2**len(seams)))==value
    return ranks, slopes

def permute(items):
    items=list(items)
    rng.shuffle(items)
    return tuple(items)

cases = singular = collapsed = bent = 0
for n in range(2, 12):
    for trial in range(12):
        # Triangle strip. Consecutive seams share a vertex.
        xx = sorted(rng.randrange(0,40) for _ in range(n+1))
        hh = [0]+[rng.randint(0,7) for _ in range(n-1)]+[0]
        if trial==0:
            xx=[0]*(n+1)
            hh=[0]*(n+1)
        if trial==1:
            hh=[0]*(n+1)
        pts=[(F(x),F((-1)**i*h)) for i,(x,h) in enumerate(zip(xx,hh))]
        bags = [permute([i,i+1,i+2]) for i in range(n-1)]
        seams = [permute([i,i+1]) for i in range(1,n-1)]
        theta = [F(hh[i],hh[i]+hh[j]) if hh[i]+hh[j] else F(1,2) for i,j in seams]
        ranks, slope = check_path(pts,bags,seams,theta,[(1,0)]*len(bags),xx[-1]-xx[0])
        assert all(t==0 for t in slope)
        singular += sum(r<2 for r in ranks)
        collapsed += sum(1 for i,j in seams if pts[i]==pts[j])
        cases += 1
for d in (-1,1):
    for width in (0,1,7):
        for m in (0,1,5):
            for n in (0,2,9):
                for a,b,c in [(3,4,5),(5,12,13),(1,0,1)]:
                    # Only the left or right endpoint is optimal, including zero seams.
                    x = width if d==1 else 0
                    pts=[(x+3*d*m,4*m),(0,0),(width,0),(x+a*d*n,b*n)]
                    bags=[permute([0,1,2]),permute([1,2,3])]
                    seam=permute([1,2])
                    end=2 if d==1 else 1
                    theta=[F(seam.index(end))]
                    dirs=[(F(-3*d,5),F(-4,5)),(F(a*d,c),F(b,c))]
                    ranks,slope=check_path(pts,bags,[seam],theta,dirs,5*m+c*n)
                    singular += sum(r<2 for r in ranks)
                    collapsed += int(width==0)
                    assert bool(slope[0]) == bool(width)
                    bent += bool(slope[0])
                    cases += 1
for r in (0,1,5):
    check_path([(0,0),(3*r,4*r)],[permute([0,1])],[],[],[(F(3,5),F(4,5))],5*r)
    cases += 1
print('Primal path costs and dual block bounds agree exactly:',cases,'paths.')
print('Singular triangle matrices:',singular,'collapsed seams:',collapsed,'nonzero seam slopes:',bent)

# The Hausdorff perturbation step for a chain of intervals in dimension one.
# The possible slope changes of this piecewise-linear objective occur at
# endpoints, hence a minimizing chain can be taken from this finite list.
def interval_cost(start,end,glues):
    x = sorted({start,end}|{i for s in glues for i in s})
    dp = {start:0}
    for lo,hi in glues+[(end,end)]:
        dp = {v:min(c+abs(v-u) for u,c in dp.items()) for v in x if lo<=v<=hi}
    return dp[end]

for case in range(1000):
    m = rng.randint(1,10)
    inp = [sorted([rng.randint(-9,9),rng.randint(-9,9)]) for _ in range(m)]
    new = [sorted([a+rng.randint(-2,2),b+rng.randint(-2,2)]) for a,b in inp]
    d = sum(max(abs(a-c),abs(b-e)) for (a,b),(c,e) in zip(inp,new))
    a,b = rng.randint(-7,7),rng.randint(-7,7)
    assert abs(interval_cost(a,b,inp)-interval_cost(a,b,new))<=2*d
print('Perturbation estimate: 1000 interval chains.')

# Test the finite diagonal exhaustion estimate with a family of monotone
# submodular coverage functions. Scores are finite sums of weighted flags.
for case in range(1000):
    nb,nc,ni = rng.randint(1,5),rng.randint(1,5),rng.randint(1,5)
    I = list(range(ni))
    B = list(range(ni,ni+nb))
    C = list(range(ni+nb,ni+nb+nc))
    union = I+B+C
    W = []
    for flag in range(25):
        sites = set(rng.sample(union,rng.randint(1,len(union))))
        # No flag seen by both private sets can miss the whole intersection.
        if sites.intersection(B) and sites.intersection(C):
            sites.add(rng.choice(I))
        W.append((rng.randint(1,9),sites))
    def score(s):
        return sum(m for m,v in W if v.intersection(s))
    def excess(L,S,T):
        return score(L+S)+score(L+T)-score(L)-score(L+S+T)
    assert excess(I,B,C)==0
    S = rng.sample(B,rng.randrange(nb+1))
    T = rng.sample(C,rng.randrange(nc+1))
    L = rng.sample(I,rng.randrange(1,ni+1))
    assert excess(I,S,T)==0
    assert 0<=excess(L,S,T)<=2*(score(I)-score(L))
print('Submodular exhaustion estimate: 1000 coverage functions.')

# Four-cycle separation. Two explicit cuts cover both demanded diagonals twice.
codes = [0,1,3,2]
def demand(u,v):
    return (codes[u]^codes[v]).bit_count()
assert all(demand(i,(i+1)%4)==1 for i in range(4))
assert demand(0,2)+demand(1,3)==4
# A Euclidean square realizes squared diagonals 2, the sum is 2 sqrt(2).
# The CAT(0) quadrilateral bound and Cauchy give the same squared sum cap 8.
sq = [(0,0),(1,0),(1,1),(0,1)]
assert all(distance2(sq[i],sq[(i+1)%4])==1 for i in range(4))
assert all(distance2(sq[i],sq[i+2])==2 for i in range(2))
assert 8 < 4**2
print('Four-cycle: one-point squared value 8, two-cut squared value 16.')
print('These are finite checks. The universal and spectral arguments are in the papers.')
