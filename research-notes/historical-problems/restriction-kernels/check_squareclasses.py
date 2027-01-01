"""Exact checks for squareclasses.tex. Python standard library only."""
from fractions import Fraction as Q
from itertools import permutations, product, combinations

def cls(root,p):
    vals = [pow(root-i,(p-1)//2,p) for i in range(4)]
    assert 0 not in vals
    return tuple(int(v!=vals[-1]) for v in vals[:-1])

assert any(cls(4,5)) and not any(cls(4,23)) and any(cls(5,23))
print("Parity obstruction, normalized exponents at 5 and 23:",cls(4,5),cls(4,23),cls(5,23))

def bitpair(i,j):
    return min((1<<i)^(1<<j),15^(1<<i)^(1<<j))

# Identify even signs modulo complements with the difference of the
# corresponding letters in the affine plane over F2.
pairs = {(i,j):bitpair(i,j) for i,j in combinations(range(4),2)}
for g in permutations(range(4)):
    action = lambda x: g[0]^g[x]
    assert len({i^j for i,j in pairs})==3
    for i,j in pairs:
        assert action(i^j)==g[i]^g[j]
        assert bitpair(i,j)==bitpair(*(set(range(4))-{i,j}))
    for i,j in product(range(4),repeat=2):
        assert action(i^j)==action(i)^action(j)
print("Even projective signs, equivariance for 24 permutations: OK")

def poly(a,t):
    A,B,C,D = a
    return (((t+A)*t+B)*t+C)*t+D

def mob(a,x,s):
    A,B,C,D = a
    l = A-x
    c = B-x*l
    U,V,W = s*s+l*s+c,(x*c-C)*s-D,s*s+x*s
    assert U*W-V==poly(a,s)
    return U,V,W

checked = 0
for a in [(1,2,-3,4),(1,-7,4,0),(0,0,1,-1),(-7,14,-8,0)]:
    A,B,C,D = a
    for x,s0,y0 in product(range(-4,5),range(-5,6),range(-3,4)):
        s,y = Q(2*s0+1,3),Q(3*y0+2,5)
        l = A-x
        c = B-x*l
        U,V,W = mob(a,x,s)
        if not poly(a,s) or not y+W:
            continue
        z = (U*y+V)/(y+W)
        # q_y r_z - f vanishes at s; q_z r_z - f is linear.
        assert (s*s+x*s+y)*(s*s+l*s+c-z)==poly(a,s)
        assert Q(V-z*W,z-U)==y
        for t in range(-2,3):
            assert (t*t+x*t+z)*(t*t+l*t+c-z)-poly(a,t)==((l-x)*z+x*c-C)*t+z*(c-z)-D
        h = Q(2*s0-1,5)
        h2 = -x-h
        assert h+h2==-x and h*h+x*h+h*h2==0 and h2*h2+x*h2+h*h2==0
        checked += 1
print("Rational quartic, inverse and endpoint checks:",checked)

def product_poly(q,r,p):
    x,y = q
    a,b = r
    return ((x+a)%p,(x*a+y+b)%p,(x*b+y*a)%p,(y*b)%p)

def sample_quartics(p):
    # Build squarefree quartics in each splitting type.
    irr = [(a,b) for a,b in product(range(8),range(1,12))
           if pow(a*a-4*b,(p-1)//2,p)==p-1]
    units = [((-(i+j))%p,(i*j)%p) for i,j in [(1,2),(4,7),(8,12),(0,1)]]
    monic = {}
    for q,r in product(irr+units,repeat=2):
        if q==r:
            continue
        a = product_poly(q,r,p)
        roots = [s for s in range(p) if poly(a,s)%p==0]
        if len(roots)==2*((q in units)+(r in units)):
            monic.setdefault({0:"2+2",2:"1+1+2",4:"1+1+1+1"}[len(roots)],set()).add(a)
    for C,D in product(range(1,9),repeat=2):
        a = (0,0,C,D)
        if (256*D**3-27*C**4)%p==0:
            continue
        r = sum(poly(a,s)%p==0 for s in range(p))
        if r==1:
            monic.setdefault("1+3",set()).add(a)
        if r==0:
            # A rootless monic quartic is irreducible unless two monic
            # quadratic factors occur. For T^4+C*T+D their coefficients
            # have x,-x and y,x^2-y.
            if not any((y*(x*x-y)-D)%p==0 and x*(x*x-2*y)%p==C
                       for x,y in product(range(p),repeat=2)):
                monic.setdefault("4",set()).add(a)
    assert len(monic)==5
    for name in sorted(monic):
        usable = 0
        for a in sorted(monic[name]):
            A,B,C,D = a
            u = -A*pow(4,-1,p)%p
            if (4*u**3+3*A*u*u+2*B*u+C)%p:
                usable += 1
                yield name,a
                if usable>=2:
                    break
        assert usable

p = 101
counts = {}
for name,a in sample_quartics(p):
    A,B,C,D = a
    rows = counts.setdefault(name,[0,0,0])
    for x in range(p):
        # Use projective infinity p, and union-find to compute actual
        # orbits of the full generating set.
        parent = list(range(p+1))
        def find(i):
            while parent[i]!=i:
                parent[i] = parent[parent[i]]
                i = parent[i]
            return i
        for s in range(p):
            if poly(a,s)%p==0:
                continue
            U,V,W = mob(a,x,s)
            for y in range(p+1):
                if y==p:
                    z = U%p
                elif (y+W)%p==0:
                    z = p
                else:
                    z = (U*y+V)*pow(y+W,-1,p)%p
                parent[find(z)] = find(y)
            if len({find(y) for y in range(p+1)})==1:
                break
        good_orbits = {find(y) for y in range(p) if pow(x*x-4*y,(p-1)//2,p)==1}
        for y in range(p):
            if product_poly((x,y),(A-x,B-x*(A-x)-y),p)==a:
                rows[1] += 1
                rows[2] += int(find(y) not in good_orbits)
                continue
            assert find(y) in good_orbits
            rows[0] += 1
print("GF(101), splitting type: valid starting pairs, excluded factors, excluded pairs without a split orbit")
for key in sorted(counts):
    print(key,*counts[key])
assert sum(x[2] for x in counts.values())>0
