"""Finite checks for the tower affine counting and mixed-difference arguments.
These do not replace the proof for arbitrary dimensions and arithmetic data."""
if not __debug__:
    raise SystemExit("Run without -O so assertions are enabled.")
from itertools import product, combinations

def basis(vectors):
    pivots={}
    for v in vectors:
        while v:
            h=v.bit_length()-1
            if h in pivots: v ^= pivots[h]
            else:
                pivots[h]=v
                break
    return tuple(pivots.values())
def rank(vs): return len(basis(vs))
def linear_span(vectors):
    out={0}
    for v in basis(vectors): out|={x^v for x in out}
    return frozenset(out)
def sigma(v): return v ^ ((v&5)<<1)
def transvection(v): return v^sigma(v)
def labels(L,balanced):
    return {f(v) for f in ((int,sigma) if balanced else (int,)) for v in L}
def direction(L,balanced):
    return linear_span(x^L[0] for x in labels(L,balanced))
def affine(L,balanced):
    return frozenset(x^L[0] for x in direction(L,balanced))
def anchors(L,balanced):
    need=direction(L,balanced)
    base=[0]
    q=direction([L[0]],balanced)
    for i,x in enumerate(L[1:],1):
        nq=direction([L[j] for j in base]+[x],balanced)
        if len(nq)>len(q):
            base.append(i)
            q=nq
    assert q==need
    return tuple(base)
def dim(space): return len(space).bit_length()-1

for balanced in (False,True):
    a=0
    for mask in range(1,1<<16):
        L=[i for i in range(16) if mask>>i&1]
        Q=direction(L,balanced)
        c=L[0]
        if balanced: assert all(transvection(x^c) in Q for x in Q)
        S=labels([L[i] for i in anchors(L,balanced)],balanced)
        # The variations for any outside label u give Q or Q plus one.
        for u in range(16):
            edges=linear_span(x^u for x in S)
            assert edges.issuperset(Q)
            assert (edges==Q)==((u^c) in Q)
            a+=1
    print('all affine-span/row checks',balanced,a,flush=True)

for balanced in (False,True):
    checks=0
    # Test the *simultaneous* row rank with small rows unprojected,
    # nonanchor large rows split into the quotient and direction bits.
    for L in product(range(16), repeat=4):
        for nlarge in (2,3):
            Q=direction(L[:nlarge],balanced)
            Qp=direction(L,balanced)
            A=anchors(L[:nlarge],balanced)
            e,f=dim(Q),dim(Qp)
            W=[]
            for i,j in combinations(range(4),2):
                if i>=nlarge: continue
                for action in ((int,sigma) if balanced else (int,)):
                    # Reciprocity is inversion in C2, hence the same action.
                    a=(action(L[j])^L[i]) if i not in A else 0
                    b=(action(L[i])^L[j]) if j not in A else 0
                    W.append((a<<(4*i)) ^ (b<<(4*j)))
            assert rank(W)>=f*(nlarge-len(A))+e*(4-nlarge),(L,A,e,f,W)
            checks+=1
    print('simultaneous row rank checks',balanced,checks,flush=True)

def monomial(r,J):
    # t_J=product(1+g_i) in the binary regular group algebra.
    return sum(1<<g for g in range(1<<r) if not g&~J)
def ringprod(u,v,r):
    z=0
    for i in range(1<<r):
        if (u>>i)&1:
            for j in range(1<<r):
                if (v>>j)&1: z ^= 1<<(i^j)
    return z
def dot(x,y): return (x&y).bit_count()%2
for r in range(7):
    n=1<<r
    ts=[monomial(r,j) for j in range(n)]
    assert rank(ts)==n
    for i in range(n):
        for j in range(n):
            assert ringprod(ts[i],ts[j],r)==(0 if i&j else ts[i|j])
            assert dot(ts[i],ts[j])==(not i&j)
    for s in range(r+2):
        M=[ts[j] for j in range(n) if j.bit_count()>=s]
        IM=[ringprod(t,ts[1<<h],r) for h in range(r) for t in M]
        assert rank(M)-rank(IM)==sum(j.bit_count()==s for j in range(n))
    assert dot(ts[0],ts[-1])==1
    print('regular algebra and polar depth',r,'OK',flush=True)
