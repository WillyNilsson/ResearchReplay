#!/usr/bin/env python3
"""Checks for labelled.tex. Standard library only. Local distances over Q,
finite paired diagrams and the higher graph operators.
An element of M is a two-bit integer. A subspace is the mask of nonzero members.
Artin vectors have bits in order a, b, b-a.
"""
from functools import lru_cache, reduce
from itertools import permutations, product
from operator import xor

M=7
e=(1,2,3)        # labels T0,Ta,Tb
subs=(0,1,2,4,7)

def mask(t):
    return 1<<(t-1)

def tensor(h,v):
    return (h if v&1 else 0) ^ ((h<<3) if v&2 else 0)

def span(*w):
    s={0}
    for x in w:
        s|={z^x for z in s}
    return frozenset(s)

def dimension(s):
    assert len(s) in (1,2,4,8)
    return len(s).bit_length()-1

def rec(X,Y,d,art):
    def C(Z):
        return sum(mask(t) for t in e if tensor(d,t) in Z)
    assert len(X)==len(Y)
    return C(X),C(Y),art,dimension(X)-dimension(X&Y)

def trivial():
    return {(M,M,0,0)}

def infinite(neg):
    if not neg:
        return trivial()
    s=set()
    for r in permutations((0,1,2)):
        art=(r[0]>r[1])+2*(r[0]>r[2])+4*(r[1]>r[2])
        s.add((mask(e[r.index(0)]),mask(e[r.index(2)]),art,1))
    return s

def inert():
    s=trivial()|{(0,0,7,2)}
    for t in e:
        y=mask(t)
        z=mask(4-t)
        s|={(y,y,z,1),(M,y,0,1),(y,M,0,1),(0,0,7^z,2)}
    return s

def orient(a,b,c,sgn,r):
    # All three differences computed in ordering r. Invert back to standard.
    u,v,w=(r.index(t) for t in e)
    table=((None,a,b),(a^sgn,None,c),(b^sgn,c^sgn,None))
    return table[u][v]+2*table[u][w]+4*table[v][w]

def tate(dim,eta,h,Y,Z,hilbert):
    D=range(1<<dim)
    if not eta:
        return span(*(tensor(x,Y) for x in D))
    return span(tensor(h,Y)^tensor(eta,Z),
                *(tensor(x,Y) for x in D if not hilbert(eta,x)))

@lru_cache(None)
def odd(p):
    # p=13,7 representative of all p>=7 with indicated -1 bit.
    eps=(p%4==3)
    s=set()
    # all valuations equal. Units with actual residue labels
    u=lambda x: int(pow(x%p,(p-1)//2,p)!=1)
    ur=span(tensor(1,1),tensor(1,2))
    for a,b in permutations(range(1,p),2):
        i,j,l=u(a),u(b),u(b-a)
        R=span(tensor(2,1)^tensor(i^eps,1)^tensor(i^j,2),
               tensor(2,2)^tensor(i^l^eps,1)^tensor(i,2))
        art=i+2*j+4*l
        s.add(rec(ur,R,2,art))
        s.add(rec(R,ur,2,art^(7*eps)))
    # closest pair, with arbitrary squareclasses h and eta. Basis unram, chi.
    hilbert=lambda x,y: ((x&1)*(y>>1))^((x>>1)*(y&1))^(eps*(x>>1)*(y>>1))
    for r,eta,h in product(permutations(e),range(4),range(4)):
        F=lambda t:tate(2,t,h,r[2],r[0],hilbert)
        j=hilbert(2,eps^eta)
        i=hilbert(2,h)^j
        s.add(rec(F(eta),F(eta^2),2,orient(i,j,j,eps,r)))
    return s

def val(t):
    assert t
    return (t&-t).bit_length()-1

def sc(t):
    h=val(t)
    return ((h&1)<<2)^((t>>h&7) in (3,7))^(2*((t>>h&7) in (3,5)))

def h2(x,y):
    return ((x&1)*(y&1))^((x>>1&1)*(y>>2))^((x>>2)*(y>>1&1))

def annulus(a,b):
    # x=N/4. Use exactly four 2-adic unit classes around each nearest root.
    R=(0,4*a,4*b)
    vals={0}
    B=max(map(val,(4*a,4*b,4*(a-b))))
    for i in range(3):
        q=R[i]
        U=[sc(q-x) if x!=q else 0 for x in R]
        U[i]=reduce(xor,U)
        vals.add(tensor(U[1],1)^tensor(U[0],2))
        for h,w in product(range(B+3),(1,3,5,7)):
            N=q+(w<<h)
            if any(N==x or val(N-x)>h for x in R):
                continue
            U=[sc(N-x) for x in R]
            if not reduce(xor,U):
                vals.add(tensor(U[1],1)^tensor(U[0],2))
    assert len(vals)==8 and len(span(*vals))==8
    return frozenset(vals)

@lru_cache(None)
def dyadic():
    s=[set() for _ in range(8)]
    rep=(1,-1,5,-5,2,-2,10,-10)
    for n,z in product(range(1,7),(1,3,5,7)):
        alpha=z<<n
        L=[annulus(b*alpha,b) for b in rep]
        for j,b in enumerate(rep):
            if n>4:
                assert L[j]==tate(3,j^1,sc(alpha),3,1,h2)
            for d in range(8):
                A,B,C=(h2(d,t) for t in (j^sc(alpha),j,j^sc(1-alpha)))
                v,w,_,di=rec(L[j],L[j^d],d,0)
                for r in permutations(e):
                    def change(q):
                        return sum(mask(r[t-1]) for t in e if mask(t)&q)
                    s[d].add((change(v),change(w),orient(A,B,C,h2(1,d),r),di))
    return s

def norm(S):
    return {(v,w,i,d%2): d for v,w,i,d in sorted(S,key=lambda e:-e[3])}

def plus(X,Y):
    s={}
    for (a,b,i,q),d in X.items():
        for (c,f,j,r),e in Y.items():
            k=(a&c,b&f,i^j,q^r)
            s[k]=min(s.get(k,10**9),d+e)
    return s

def shift(X,q):
    return {k:d+q for k,d in X.items()}

def fold(*sets):
    return reduce(plus,sets,norm(trivial()))

def stable(X):
    seq=[norm(trivial())]
    for i in range(1,21):
        Y=plus(seq[-1],X)
        if i>=2 and Y==shift(seq[-2],2):
            return seq,i-2
        seq.append(Y)
    raise RuntimeError

def inertia_closure():
    s=norm(trivial())
    layers=0
    while plus(s,norm(inert()))!=s:
        s=plus(s,norm(inert()))
        layers+=1
    return s,layers


def check():
    I,r=inertia_closure()
    A=norm(infinite(1))
    B=norm(odd(5))
    assert len(I)==81 and r==4
    assert plus(I,I)==I
    assert plus(I,norm(odd(3)))==plus(I,A)==plus(I,norm(odd(7)))
    assert plus(I,norm(odd(13)))==plus(I,B)
    types=(I,A,I,A,B,A,B,A)
    assert [len(S) for S in dyadic()]==[1,34,20,34,52,46,52,46]
    for d,S in enumerate(dyadic()):
        assert plus(I,norm(S))==plus(I,types[d])
        assert min(t[3] for t in S)==int(d not in (0,2))
    seqA,nA=stable(A)
    seqB,nB=stable(B)
    assert (nA,nB)==(3,4)
    for h in range(0,len(seqA),2):
        for j in range(len(seqB)):
            X=fold(I,seqA[h],seqB[j])
            for a,b in product(subs,repeat=2):
                p=2 if a==7 else int(bool(a))
                p+=2 if b==7 else int(bool(b))
                Y=max(h+j,4-p)
                expected=None if (h and (a&b or a==M or b==M)) or (p==4 and h+j!=0) else Y+(Y&1)
                assert X.get((a,b,0,0))==expected,(a,b,h,j,X.get((a,b,0,0)),expected)
    print("Q2 record counts for 1, -1, 5, -5, 2, -2, 10, -10:",
          [len(S) for S in dyadic()])
    print("Inert closure:",len(I),"states.")
    print("Two-place shifts stabilize from",nA,"and",nB,"respectively.")
    print("All tested rational labelled minima agree with the distance formula.")


from random import Random
from itertools import combinations
def rank(vectors):
    basis = {}
    for x in vectors:
        while x:
            t = x.bit_length()
            if t not in basis:
                basis[t] = x
                break
            x ^= basis[t]
    return len(basis)


def add_span(space, v):
    return space | frozenset(x ^ v for x in space)


def subspaces(n):
    zero = frozenset([0])
    spaces = {zero}
    for v in range(1, 1 << n):
        spaces |= {add_span(s, v) for s in spaces if v not in s}
    return sorted(spaces, key=lambda a: (len(a), sorted(a)))



def graphs():
    """Test products for every generating image and the physical doubling."""
    rng = Random(37801)
    identity = 9  # little-endian binary columns
    images = physical = 0

    def apply(t, v):
        return ((t & 3)*(v & 1)) ^ ((t >> 2)*(v >> 1))

    def mul(t, w):
        return apply(t, w & 3) | (apply(t, w >> 2) << 2)

    def invertible(t):
        return len({apply(t, i) for i in range(4)}) == 4

    def check_one(b0, b1, b2, b3, result, mixed):
        lab = [b0]
        edges = set()
        out = 0
        for b in (b2, b1, b3):
            nxt = len(lab)
            for _ in range(2):
                v = len(lab)
                edges.update([(out, v), (v, v+1)])
                lab.extend([0, b])
            out = nxt
        assert len(lab) == 13
        n = len(lab)*2
        if mixed:
            lab = [t ^ (((t ^ (t>>3))&1)*identity) for t in lab]
        bits = [set() for _ in range(n + 2*mixed)]
        if mixed:
            for p, q in product((n,n+1), (2*out,2*out+1)):
                bits[p].add(q)
                bits[q].add(p)
        for a, ta in enumerate(lab):
            if (ta ^ (ta >> 3)) & 1:
                bits[2*a+1].add(2*a)
            for c in range(a+1, len(lab)):
                cross = rng.randrange(2) if ta and lab[c] else 0
                for i, j in product(range(2), repeat=2):
                    bit = (a, c) in edges and i == j
                    if bit:
                        bits[2*a+i].add(2*c+j)
                    if bit ^ cross:
                        bits[2*c+j].add(2*a+i)

        def system(x):
            y = 0
            for i, neighbors in enumerate(bits):
                u = (x >> (2*i)) & 3
                r = apply(lab[i//2], u) if i < n else u  # link to old zero
                for j in neighbors:
                    r ^= u ^ ((x >> (2*j)) & 3)
                y |= r << (2*i)
            return y

        # Solve the entire doubled graph directly, with random reciprocity bits.
        basis = {}
        for i in range(2*len(bits)):
            z, u = system(1<<i), 1<<i
            while z:
                k = z.bit_length()
                if k not in basis:
                    basis[k] = (z,u)
                    break
                a, b = basis[k]
                z, u = z^a, u^b
            assert z
        for v in range(1,4):
            expected = apply(result,v)
            # Ordinary data at both roots, mixed data at only one root.
            z = rhs = v*(4 if mixed else 5)
            sol = 0
            while z:
                a,b = basis[z.bit_length()]
                z,sol = z^a,sol^b
            assert system(sol)==rhs
            if mixed:
                assert (sol>>(2*n)) == 5*expected
                assert ((sol>>(4*out))^(sol>>(4*out+2)))&3 == expected
            else:
                assert (sol>>(4*out))&15 == 5*expected
                assert all(((sol>>(2*i))^(sol>>(2*i+2)))&3==0 for i in range(0,n,2))

    for space in subspaces(4):
        alg = set(space) | {identity}
        while True:
            new = alg | {x ^ y for x in alg for y in alg} | {mul(x, y) for x in alg for y in alg}
            if new == alg:
                break
            alg = new
        if len(alg) != 16:
            continue
        images += 1
        b0 = min(t for t in space if invertible(t))
        b1 = min(t for t in space if t != identity and not invertible(t ^ identity))
        inv = next(w for w in range(16) if mul(b0, w) == identity)
        outputs = set()
        for b2, b3 in product(sorted(space), repeat=2):
            r = mul(b3 ^ identity, mul(b1 ^ identity, mul(b2 ^ identity, inv)))
            assert not invertible(r)
            outputs.add(r)
            check_one(b0, b1, b2, b3, r, False)
            check_one(b0, b1, b2, b3, r, True)
            physical += 1
        assert rank(outputs) == 4
    print("generating images:", images, "ordinary and mixed graph pairs solved:", physical)


def reverse_check(shape, action):
    """Construct the two ground groups directly from the upper group."""
    mods = tuple(1<<j for j in shape for _ in range(2))
    N = max(mods)
    pts = list(product(*(range(d) for d in mods)))
    idx = {x:i for i,x in enumerate(pts)}
    X = range(len(pts))
    add = [[idx[tuple((a+b)%d for a,b,d in zip(x,y,mods))]
            for y in pts] for x in pts]
    neg = [idx[tuple((-a)%d for a,d in zip(x,mods))] for x in pts]
    J = [[sum((x[k]*y[k+1]-x[k+1]*y[k])*(N//mods[k])
                   for k in range(0,len(mods),2))%N for y in pts] for x in pts]
    S = [idx[action(x,mods)] for x in pts]
    assert all(S[S[x]]==x and J[x][S[x]]==0 for x in X)
    assert all(J[S[x]][S[y]]==J[x][y] for x,y in product(X,repeat=2))
    ns = [[add[x][S[x] if i==0 else neg[S[x]]] for x in X] for i in range(2)]
    def dot(A,B):
        return all(not J[x][y] for x in A for y in B)
    def scale(bits,basis):
        return reduce(lambda a,b:add[a][b],
                      [v for j,v in enumerate(basis) if bits>>j&1],0)
    def log(k):
        assert k>0 and not k&(k-1)
        return k.bit_length()-1
    h = log(len(pts))-sum(log(len(set(n))) for n in ns)
    assert h>=0 and h%2==0
    sides = []
    for i,ni in enumerate(ns):
        H = {x for x in X if ns[1-i][x]==0}
        U = set(ni)
        base = []
        for x in sorted(H):
            if x not in U:
                U |= {add[x][u] for u in U}
                base.append(x)
        assert len(base)==h
        side = []
        for A in subspaces(h):
            a = log(len(A))
            if a>2:
                continue
            frame = []
            for v in sorted(A):
                if v not in span(*frame):
                    frame.append(v)
            Z = [scale(v,base) for v in frame]
            I = {add[scale(v,base)][q] for v in A for q in set(ni)}
            orth = [x for x in X if dot([x],I)]
            project = [min(add[x][q] for q in orth) for x in X]
            C = sorted(set(project))
            B = list(product(C,range(1<<a)))
            z = [scale(mask,Z) for mask in range(1<<a)]
            def image(t):
                x,b = t
                return add[ni[x]][z[b]]
            def lift(x):
                return project[x],0
            def combine(t,u):
                x,b = t
                y,c = u
                return project[add[add[x][y]][z[b&c]]], b^c
            def form(t,u):
                x,b = t
                y,c = u
                half = (J[Z[0]][Z[1]]*((b&1)*(c>>1)-(b>>1)*(c&1))
                        if a==2 else 0)
                return (2*(J[x][ni[y]] + J[z[b]][y] - J[z[c]][x])+half)%(2*N)
            assert {image(t) for t in B}==I
            assert all(image(lift(x))==ni[x] for x in X)
            generator = [lift(idx[tuple(int(j==k) for j in range(len(mods)))])
                         for k in range(len(mods))]+[(0,1<<k) for k in range(a)]
            assert {t for t in B if all(form(t,w)==0 for w in generator)}=={(0,0)}
            assert all(form(t,t)==0 and lift(image(t))==combine(t,t) for t in B)
            assert all(form(t,lift(x))==2*J[image(t)][x] for x,t in product(X,generator))
            for t,u in product(B,generator):
                tu=combine(t,u)
                assert image(tu)==add[image(t)][image(u)]
                assert all((form(tu,w)-form(t,w)-form(u,w))%(2*N)==0 for w in generator)
            assert sum(image(t)==0 for t in B)==1<<a
            n2=log(sum(combine(t,t)==(0,0) for t in B))
            assert n2%2==0
            side.append((a,I,n2,log(len(B))))
        sides.append(side)
    pairs = 0
    counts = {}
    for (a,I,n0,b0),(b,K,n1,b1) in product(*sides):
        if not dot(I,K):
            continue
        D=4+log(len(pts))-b0-b1
        assert h==D-4+2*(a+b)
        assert D>=4+n0+n1-2*(a+b+log(len(I&K)))
        counts[a,b]=counts.get((a,b),0)+1
        pairs+=1
    def gaussian(u,v):
        x=y=1
        if u<v:
            return 0
        for i in range(v):
            x*=2**u-2**i
            y*=2**v-2**i
        return x//y
    for a,b in product(range(3),repeat=2):
        assert counts.get((a,b),0)==gaussian(h,a)*gaussian(h-a,b)
    return sum(map(len,sides)),pairs

def reconstruction():
    instances = []
    for shape in ((1,),(2,),(3,),(1,1),(1,2),(2,2)):
        instances.append((shape,lambda x,d:x))
        if max(shape)>1:
            instances.append((shape,lambda x,d:tuple((-a)%m for a,m in zip(x,d))))
    for shape in ((1,1),(2,2)):
        instances.append((shape,lambda x,d:x[2:]+x[:2]))
    for scalar in (3,5):
        instances.append(((3,),lambda x,d,s=scalar:tuple(s*t%8 for t in x)))
    checks=[reverse_check(shape,action) for shape,action in instances]
    print("upper actions, constructed sides, orthogonal pairs:",
          len(checks),sum(x for x,_ in checks),sum(y for _,y in checks))
def families():
    def bit(t,p):
        assert t%p
        return int(pow(t,(p-1)//2,p)!=1)
    def matrix(a,b,p):
        return tuple(bit(t,p) for t in (-a,a*(a-b),a*b,a))
    def kill(F,eps):
        a,b,c,d=F
        return frozenset(x for x in e if ((a^eps)*(x&1)^b*(x>>1))==0
                         and (c*(x&1)^(d^eps)*(x>>1))==0)
    P = [p for p in range(5,3000,24)
         if all(p%d for d in range(2,int(p**0.5)+1))]
    assert P[:2]==[5,29]
    F=(0,1,1,0)
    assert all(matrix(1,3,p)==F for p in P)
    def row(a,b):
        return (frozenset(),kill(F,b))[::1-2*a]
    counts=set()
    for a,b,c,d in product(range(2),repeat=4):
        t=tuple(u&v for u,v in zip(row(a,b),row(c,d)))
        assert any(t)==(b==d==1 and a==c)
        counts.add(tuple(map(tuple,t)))
    assert counts=={((),()),((3,),()),((),(3,))}
    G=matrix(2,5,19)
    assert G==(0,1,1,1) and not kill(G,0) and not kill(G,1)
    assert 19*139%120==1
    assert bit(-3,17)==1 and bit(-1,17)==0
    print("sampled primes 5 mod 24:",len(P),"local profile pairs:",16,
          "second fixed family and two unramified bits: OK")
def profiles():
    """Compare the h table with direct enumeration of ranks and inert-prime counts."""
    n=0
    for bit,u,v in product((0,1),range(3),range(3)):
        for compat in range(2 if (u,v)==(2,2) and not bit else 1):
            # Express h minus the distance at S. r is the number of new primes.
            direct=set()
            for r in range(bit,43,2):
                if r:
                    direct.add(2*r-4)
                    continue
                for a,b in product(range(0,u+1,2),range(0,v+1,2)):
                    if u==v==2 and (a+b)//2%2!=compat:
                        continue
                    direct.add(-4+2*(u+v)-a-b)
            t=tuple(sorted((u,v)))
            start=-2 if bit else (-4 if t==(0,0) else 0)
            table=set(range(start,77,4))
            if not bit and t in ((0,1),(0,2)):
                table.add(-2)
            if not bit and (t==(1,2) or t==(2,2) and compat):
                table.add(2)
            assert table=={x for x in direct if x<=76}
            n+=1
    print("local spectrum rows with order and compatibility:",n)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check()
    profiles()
    families()
    graphs()
    reconstruction()
