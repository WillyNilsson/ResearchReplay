"""Independent exact checks of the rank-five version of quartic.tex.

This program tests the finite combinatorics. In particular it does not prove
the geometric or Hodge-theoretic assertions. Standard Python 3 only.
"""
from fractions import Fraction as Q
from itertools import product, permutations
from math import gcd


def make(t, ep=1, p=4, variant='ordinary'):
    b = 3 if variant == 'wide' else 4
    first = [(t, 1)] * p + [(-p*t, -p)]
    u = Q(1,2)+ep*t
    second = [(u, ep)] * b + [(-b*u, -ep*b)]
    if ep == -1:
        third = [(-t,-1),(-t,-1),(2*t,2)]
    elif variant=='wide':
        third = [(-2*t,-2),(3*t+Q(1,2),3),(Q(1,2)-t,-1)]
    else:
        third = [(-2*t,-2),(-2*t,-2),(4*t,4)]
    if variant == 'swap':
        second = first
    return first, second, third


def dimensions(row, v):
    return sum((v*x)%1 for x,n in row)-1


def flags(row):
    lower, upper = [], []
    d = dimensions(row,1)
    assert d.denominator==1 and d>=0
    d=int(d)
    for x,n in row:
        r=x%1
        assert r
        for l in range(abs(n)):
            if n>0:
                upper.append((1-r+l)/n)
            else:
                lower.append((r+l)/(-n))
    assert len(lower)==len(upper)
    return [-1]*d+sorted(lower),sorted(upper)+[2]*d


def survivors(rows, word=None):
    f=list(map(flags,rows))
    out=[ii for ii in product(*(range(len(hi)) for lo,hi in f))
         if all(f[i][1][ii[i]]>f[j][0][ii[j]] for i,j in permutations(range(3),2))]
    if word:
        start=[0]*3
        for ji in word.split():
            j,i,u=map(int,ji)
            j-=1
            i-=1
            t=f[j][0][start[j]]
            assert u==sum(x<=t for x in f[i][1]), (word,ji,start,t)
            assert u>=start[i], (word,ji,start,t)
            start[i]=u
        assert start[i] == len(f[i][1])
        assert not out
    return out


standard = [
    ('131 324 233 314','121 231 314'),
    ('324 232 314 134','231 314 124'),
    ('231 314 133 324','314 123 232'),
    ('314 132 324 234','314 122 232')
]
wide = [
    ('131 323 233 31p', '121 231 31p'),
    ('323 232 31p', '231 31p'),
    ('323 232 31p 133', '231 31p 123'),
    ('231 31p 132 323', '31p 122 232'),
    ('231 31p 132 323', '31p 122 232'),
    ('31p 131 323 233', '31p 121 232')
]
swapped = [[(0,0,0)],[(0,0,0),(4,4,2)],[(4,4,1)],[(4,4,1)]]
for j in range(4):
    t = Q(2*j+1,8)
    for k,eps in enumerate((1,-1)):
        survivors(make(t,eps),standard[j][k])
    assert survivors(make(t,-1,variant='swap')) == swapped[j]
print("§§4, 23 ordinary certificates and swap survivors match")
nw=0
for p in [4,5,6]:
    points=[Q(0),Q(1,6),Q(1,p),Q(1,2),1-Q(1,p),Q(5,6),Q(1)]
    for j in range(6):
        walls=sorted({points[j],points[j+1]}|{Q(i,p) for i in range(1,p) if points[j]<Q(i,p)<points[j+1]})
        for a,b in zip(walls,walls[1:]):
            for k,eps in enumerate((1,-1)):
                survivors(make((a+b)/2,eps,p,'wide'),wide[j][k].replace('p',str(p)))
                nw+=1
print("§23 further rank subintervals checked",nw)


def unitlist(N):
    return [v for v in range(N) if gcd(v,N)==1]


def positive(N, b, x):
    if x%N==1 or x%N==b:
        return x%N,1
    assert (-x)%N in (1,b)
    return (-x)%N,-1


for N,b in [(8,3),(10,3),(12,5)]:
    choices=set()
    units=unitlist(N)
    for eps in (1,-1):
        a,brow,c=make(Q(1,N),eps)
        ds=[tuple(int(dimensions(x,v)) for v in (1,b)) for x in (a,brow,c)]
        want = [(0,1),(2,3),(1,0)] if eps==1 else [(0,1),(1,0),(1,1)]
        assert ds==want,(N,eps,ds)
        # Compare actual signs on the two passive slots for every field conjugate.
        for v in (b,-b):
            w=[]
            for gamma in units:
                lab = pow(gamma,-1,N)*v % N
                d=[int(dimensions(x,lab)) for x in (a,brow,c)]
                induced = [3-2*d[0],3-2*d[1],1-2*d[2]]
                active_place, gsign=positive(N,b,gamma*b)
                active_slot=0 if active_place==b else 1
                assert d[active_slot] in (1,2)
                assert abs(induced[1-active_slot])==3
                assert induced[1-active_slot]+3*induced[2]==0
                # A_v=W_v. B_-v=W'_(bv), B_+v=W'_(-bv).
                expected=positive(N,b,v if active_slot==0 else -eps*b*v)
                assert expected==(active_place,gsign*induced[active_slot])
            for j in (1,b):
                gamma=j*pow(b,-1,N)%N
                lab=pow(gamma,-1,N)*v%N
                slot=a if j==b else brow
                w.append(3-2*int(dimensions(slot,lab)))
            choices.add(tuple(w))
    assert choices==set(product((1,-1),repeat=2))
    print("§§6,12 N",N,"possible independent orientations", sorted(choices))
    ntypes=0
    for a in units:
        for i,j in product((1,-1),repeat=2):
            O={i%N,j*b%N}
            hol={pow(g,-1,N)*a%N for g in units if g*a%N in O}
            assert hol|{(-x)%N for x in hol}==set(units) and len(hol)==2
            for g in units:
                desired = 2 if g*a%N in O else -2
                chi = 1 if pow(g,-1,N)*a%N in hol else -1
                assert desired == 2*chi
            ntypes+=1
    print("§15 determinant square N",N,"holomorphic embeddings and types",ntypes)


def decompose(vals):
    low,high=min(vals),max(vals)
    assert (low-high)%2==0
    e=(high-low)//2
    cen=(high+low)//2
    signs=[]
    for h in range(e):
        v=tuple(1 if 2*h < x-low else -1 for x in vals)
        assert v.count(1) in (1,len(vals)-1)
        signs.append(v)
    assert all(cen+sum(u[i] for u in signs)==x for i,x in enumerate(vals))
    return e,cen


nfunc=0
for r in (2,3):
    for parity in [0,1]:
        for vals in product(range(-6+parity,7,2),repeat=r):
            decompose(vals)
            nfunc+=1
print("§14 sign decompositions for all ranges in [-6,6]",nfunc)
for p,q in product(range(7),repeat=2):
    # Evaluate traceless circle weights by taking all corner weights.
    t=[Q(4,3),Q(-2,3),Q(-2,3)]
    weights=[p*x-q*y for x in t for y in t]
    assert (max(weights),min(weights))==(p+q+Q(p-q,3),-p-q+Q(p-q,3))
print("§13 SL3 Cartan extremes through p,q=6")


def top(m, x, y):
    if (x^y)!=(1<<m)-1:
        return 0
    k=x.bit_count()
    exponent=k*(k-1)//2
    for i in range(m):
        if (x>>i)&1:
            exponent+=(y&((1<<i)-1)).bit_count()
    return (-1)**exponent


def operate(i, x, contraction):
    if ((x>>i)&1)!=contraction:
        return (0,0)
    return ((-1)**((x & ((1<<i)-1)).bit_count()), x^(1<<i))


for m in (2,4,6):
    for x,y,i,c in product(range(1<<m),range(1<<m),range(m),(0,1)):
        sx,xp=operate(i,x,c)
        sy,yp=operate(i,y,c)
        assert sx*top(m,xp,y)==sy*top(m,x,yp)
    print("§15 Clifford generator adjoints on all exterior basis vectors m",m)


def d(N,weights,v):
    assert sum(weights)%N==0
    r=[a*v%N for a in weights]
    assert all(r) and sum(r)%N==0
    return sum(r)//N-1


for weights in [(1,1,1,1,1),(1,1,1,2),(1,2,2)]:
    assert [d(5,weights,v) for v in (1,2)]==[0,1]
print("§16 Kondo marks with 0,1,2 double points")
for N,k in ((10,6),(8,5),(12,6)):
    weights=[1]+[2]*5+[1] if N==12 else [1]*k+[N-k]
    h=7 if N==12 else 3
    P=[d(N,weights,v) for v in unitlist(N)]
    rank=len(weights)-2
    positive=[1,h]
    assert [d(N,weights,v) for v in positive]==[0,1]
    if N==12:
        L=[1 if v%6==1 else 0 for v in unitlist(N)]
    else:
        L=[d(N,[1,1,N-2],-v) for v in unitlist(N)]
    assert sum(x*y for x,y in zip(P,L))==1
    assert sum((rank-x)*(1-y) for x,y in zip(P,L))==1
    assert sum(x*(1-y)+(rank-x)*y for x,y in zip(P,L))==4*rank-2
    print("§§19–21 N",N,"rank",rank,"primitive labels",unitlist(N),"d",P,"L",L)

