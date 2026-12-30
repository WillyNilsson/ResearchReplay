"""Finite tests over F_2 for the matrix formulas with truncated monomial rings."""
from itertools import product
from random import Random


def basis(vectors):
    by_pivot = {}
    for value in vectors:
        while value:
            pivot=value.bit_length()-1
            if pivot not in by_pivot:
                by_pivot[pivot]=value
                break
            value ^= by_pivot[pivot]
    return list(by_pivot.values())


def kernel(columns):
    pivots={}
    deps=[]
    for j,value in enumerate(columns):
        i=1<<j
        while value:
            pivot=value.bit_length()-1
            if pivot not in pivots:
                pivots[pivot]=(value,i)
                break
            other,witness=pivots[pivot]
            value ^= other
            i ^= witness
        if not value:
            deps.append(i)
    return deps


def ring_monomials(n,omitted):
    return [(i,d-i) for d in range(n) for i in range(d+1)
            if not any(i>=a and d-i>=b for a,b in omitted)]


def columns(mat,mons):
    length=len(mons)
    index={v:i for i,v in enumerate(mons)}
    ret=[]
    for col in zip(*mat):
        for i,j in mons:
            image=0
            for row,entry in enumerate(col):
                for k,(a,b) in enumerate(mons):
                    if entry>>k&1 and (a+i,b+j) in index:
                        image ^= 1<<(row*length+index[a+i,b+j])
            ret.append(image)
    return ret


def project(v,n,a,q):
    return sum(((v>>(j*n))&((1<<a)-1))<<(j*a) for j in range(q))


def compare(mat,mons):
    n=len(mons)
    degree=max(map(sum,mons))
    q=len(mat[0])
    all_cols=columns(mat,mons)
    ker=kernel(all_cols)
    rank=len(basis(all_cols))
    for a in range(1,degree+2):
        small=[m for m in mons if sum(m)<a]
        s=len(small)
        cols=columns(mat,small)
        projected=[project(v,n,s,q) for v in ker]
        direct=len(kernel(cols))-len(basis(projected))
        mod_rank=len(basis(cols))
        powered_rank=len(basis(v for j,v in enumerate(all_cols) if j%n>=s))
        predicted=rank-powered_rank-mod_rank
        assert direct==predicted>=0
        if a==1:
            special=direct
        if a==degree:
            assert direct==rank-mod_rank
    return special


def transpose(mat):
    return list(zip(*mat))


def width(mons):
    # For monomial quotients, maximum monomial ideal generator count.
    # Check via all antichains. Test cases have at most 10 monomials.
    greatest=0
    best=[]
    for m in range(1,1<<len(mons)):
        if m.bit_count()<=greatest:
            continue
        occ=[i for i in range(len(mons)) if m>>i&1]
        if all(not (mons[i][0]<=mons[j][0] and mons[i][1]<=mons[j][1])
               for i in occ for j in occ if i!=j):
            greatest=len(occ)
            best=occ
    return greatest,best


def check():
    rng=Random(401014)
    for n,omitted in [(2,[]),(3,[]),(4,[]),(4,[(1,1)]),(4,[(0,2)]),
                      (5,[(1,2),(2,0)]),(5,[(1,1),(3,0),(0,3)])]:
        mons=ring_monomials(n,omitted)
        d,best=width(mons)
        maximal=[[1<<i for i in best]]
        assert (compare(maximal,mons),compare(transpose(maximal),mons))==(d,1)
        ntest=0
        for p,q in product(range(1,4),repeat=2):
            for _ in range(80):
                mat=[[rng.randrange(1<<(len(mons)-1))*2 for _ in range(q)] for _ in range(p)]
                r=compare(mat,mons)
                t=compare(transpose(mat),mons)
                assert r<=d*t and t<=d*r
                ntest+=1
        print(f"order {n}, additional vanishing exponents {omitted}: {ntest} matrices with duals, extremal pair ({d},1) passed")


if __name__=="__main__":
    check()
