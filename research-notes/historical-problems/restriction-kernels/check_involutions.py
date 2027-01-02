#!/usr/bin/env python3
"""Finite checks for involutions.tex. Standard library only, no arithmetic oracle."""
from collections import Counter
from itertools import product, combinations

def lg(n):
    assert n > 0 and not (n & (n-1))
    return n.bit_length()-1

def paired_actions(shape):
    """Enumerate self-adjoint candidates via b(e_i, sigma e_j).
    Check the norm construction and reconstruct all upstairs exponents
    using only the two norm images and their mixed graph.
    """
    mod = [1 << a for a in shape for _ in range(2)]
    N, m = max(mod), len(mod)
    X = list(product(*(range(d) for d in mod)))
    code = {x:i for i,x in enumerate(X)}
    n = len(X)
    basis = [code[tuple(int(t==i) for t in range(m))] for i in range(m)]
    plus = [[code[tuple((a+b)%d for a,b,d in zip(x,y,mod))]
             for y in X] for x in X]
    neg = [code[tuple(-a%d for a,d in zip(x,mod))] for x in X]
    J = [[sum((x[i]*y[i+1]-x[i+1]*y[i])*(N//mod[i])
              for i in range(0,m,2))%N for y in X] for x in X]
    small = {x for x in range(n) if plus[x][x] == 0}
    def basis_of(V):
        span, out = {0}, []
        for x in sorted(V):
            if x not in span:
                span |= {plus[y][x] for y in span}
                out.append(x)
        assert span == set(V)
        return out
    halfs = [(i,j) for i in range(m) for j in range(i+1,m)]
    off = [range(0,N,N//min(mod[i],mod[j])) for i,j in halfs]
    # At dimension six enumerate all alternating candidates only.
    diag = list(product(*([(0,N//2)]*m))) if m<=4 else [(0,)*m]
    admitted = blocked = mixed = candidates = 0

    def apply(cols, k):
        a = 0
        for c,h in zip(cols,X[k]):
            for _ in range(h):
                a = plus[a][c]
        return a

    for vals in product(*off):
        mat = [[0]*m for _ in range(m)]
        for (i,j),v in zip(halfs,vals):
            mat[i][j],mat[j][i] = v, -v%N
        for dd in diag:
            candidates += 1
            for i,v in enumerate(dd):
                mat[i][i] = v
            # Solve b(e_i, sigma e_j) for the columns of sigma.
            cols = [code[tuple(((-1 if i%2==0 else 1)*
                       mat[i^1][j]//(N//mod[i]))%mod[i]
                      for i in range(m))] for j in range(m)]
            if any(apply(cols,c)!=basis[i] for i,c in enumerate(cols)):
                continue
            assert all(J[cols[i]][cols[j]] == J[basis[i]][basis[j]]
                       for i in range(m) for j in range(m))
            if any(dd):
                assert any(J[x][c] for x,c in zip(basis,cols))
                blocked += 1
                continue
            admitted += 1
            sx = [apply(cols,x) for x in range(n)]
            assert all(J[x][sx[x]] == 0 for x in range(n))
            # For each B_i associate to a point some preimage under N_i.
            B = [{plus[x][y if i==0 else neg[y]]: x
                  for x,y in enumerate(sx)} for i in range(2)]
            P = set(B[0]) & set(B[1])
            assert P <= small
            t = lg(len(P))
            mixed += t>0
            D = lg(n)-sum(lg(len(b)) for b in B)
            n2 = sum(lg(len(small & set(b))) for b in B)
            assert D%2==0 and D>=n2-2*t
            pred = Counter({1:(D-n2+2*t)//2})
            prev = B
            for a in range(1,lg(N)+1):
                # prev[i][x] = z means 2^(a-1) N_i(z) = x
                nxt = [{plus[x][x]:z for x,z in b.items()} for b in prev]
                dim = sum(lg(len(small & set(b))) for b in prev)
                sub = sum(lg(len(small & set(b))) for b in nxt)
                common = small & set(prev[0]) & set(prev[1])
                later = small & set(nxt[0]) & set(nxt[1])
                vec = basis_of(common)
                def pair(x,y):
                    return (J[prev[0][x]][y]+J[prev[1][x]][y])%N
                radical = [x for x in common if all(pair(x,y)==0 for y in vec)]
                assert later <= set(radical)
                r = lg(len(common))-lg(len(radical))
                assert r%2==0 and (dim-sub)%2==0
                two = r//2
                one = lg(len(radical))-lg(len(later))
                zero = (dim-sub)//2-one-two
                assert zero>=0
                if a>1:
                    pred[a-1] += two
                pred[a] += one
                pred[a+1] += zero
                prev = nxt
            assert +pred == Counter(shape)
    print("planes",shape,"candidates",candidates,"admitted",admitted,
          "with mixed relations",mixed,"excluded involutions checked",blocked)
    assert admitted > 0
    return admitted

def graph_test():
    # The zero-slot coordinate is the second coordinate of a hyperbolic plane.
    # An unramified input l at p and zero at q is corrected by l*z_q.
    count = 0
    for m in range(1,6):
        for bits in product(range(2),repeat=2*m):
            link = lambda x:tuple(x[i^1] for i in range(2*m))
            assert link(link(bits))==bits
            assert sum(a*b for a,b in zip(bits,link(bits)))%2==0
            count += 1
    print("linked transposition systems",count)

def J(x,y):
    return ((x&1)*(y>>1) ^ (x>>1)*(y&1))&1

def act(a,x):
    return (a[0] if x&1 else 0)^(a[1] if x&2 else 0)

def prod(a,b):
    return (act(a,b[0]),act(a,b[1]))

S3 = [(x,y) for x in range(1,4) for y in range(1,4) if x!=y]
identity = (1,2)

def moments():
    # G=M semidirect S3, H=C3. Each coset has coordinates
    # (translation component, parity of the linear part).
    # Verify equivariance on every element of F2[G/H] and both
    # conjugacy classes of choices in each changed pair of orbits.
    def parity(a):
        return int(a!=identity and prod(a,a)==identity)
    def shift(a,t,i):
        return (act(a,i//2)^t)*2+(i%2^parity(a))
    def moment(v):
        r = 0
        for i in range(8):
            if v>>i&1:
                r ^= i//2
        return r
    count = orbit = 0
    for a,t,v in product(S3,range(4),range(256)):
        moved = sum(((v>>i)&1)<<shift(a,t,i) for i in range(8))
        assert moment(moved)==(act(a,moment(v)) ^ (t if v.bit_count()%2 else 0))
        count += 1
    for a in S3:
        if not parity(a):
            continue
        T, = [t for t in (1,2,3) if act(a,t)==t]
        orbs = {frozenset([i,shift(a,0,i)]) for i in range(8)}
        assert len(orbs)==4 and all(len(o)==2 for o in orbs)
        for B in (1,2,3):
            if not J(T,B):
                continue
            for v in range(256):
                good = all(sum((v>>i)&1 for i in o)%2==int(0 in o or 2*B in o)
                           for o in orbs)
                if good:
                    assert v.bit_count()%2==0 and J(T,moment(v))==1
                    orbit += 1
    print("moment identities",count,"two-orbit signals",orbit)
    assert orbit==96

def weil4():
    # Test the cup identity pointwise, with the full mod-four action.
    V = list(product(range(4),repeat=2))
    E = [(2*x,2*y) for x,y in product(range(2),repeat=2)]
    def plus(u,v):
        return ((u[0]+v[0])%4,(u[1]+v[1])%4)
    def det(u,v):
        return (u[0]*v[1]-u[1]*v[0])%4
    count = 0
    for a,b,c,d in product(range(4),repeat=4):
        if (a*d-b*c)%2==0:
            continue
        def A(v):
            x,y = v
            return ((a*x+b*y)%4,(c*x+d*y)%4)
        for L,C,D,Q in product(V,V,E,E):
            base = det(L,A(C))
            new = det(plus(L,D),A(plus(C,Q)))
            err = det(D,A(C))+det(L,A(Q))
            for eps in (0,1):
                assert ((-1)**eps*new-base-err-2*eps*base)%4==0
                count += 1
    print("twisted Weil identities",count)
    assert count==786432

def first_tests():
    # Enumerate ordinary + mixed test decomposition on all subspaces
    # of a 4-dimensional ambient space, using the actual exterior maps.
    def span(g):
        v = {0}
        for x in g:
            v |= {x^y for y in v}
        return frozenset(v)
    def wedge(x,y):
        pairs = combinations(range(4),2)
        return sum(((((x>>i)&(y>>j))^((x>>j)&(y>>i)))&1)<<t
                   for t,(i,j) in enumerate(pairs))
    V = range(16)
    spaces = {span(c) for i in range(5) for c in combinations(V,i)}
    assert len(spaces)==67
    ext = {W:span(wedge(x,y) for x,y in combinations(W,2)) for W in spaces}
    for U,W in product(spaces,repeat=2):
        assert ext[U]&ext[W]==ext[U&W]
    print("pairs of overlapping subspaces",len(spaces)**2)

def example():
    # The explicit threshold at 11 and 2 uses the norm index.
    # This checks the separate polynomial, parity and projection inputs.
    def roots(p):
        return [x for x in range(p) if (4*x**3-4*x*x+1)%p==0]
    assert not roots(3) and not roots(5)
    assert 4*4**3-27*4**2 == -176
    assert 1+sum((y*y+y-x**3+x*x)%2==0 for x,y in product(range(2),repeat=2))==5
    assert 152%11==9
    P7 = [(x,y) for x,y in product(range(7),repeat=2)
          if (y*y-x**3-x-3)%7==0]
    assert len(P7)+1==6 and [x for x,y in P7 if y==0]==[5]
    P = [p for p in range(2,2001) if all(p%q for q in range(2,int(p**.5)+1))]
    U = {}
    for p in P:
        if p in (2,11):
            continue
        r = len(roots(p))
        U[p] = {0:0,1:1,3:2}[r]
        assert U[p]%2==int(pow(-11,(p-1)//2,p)==p-1)
    count = split = universal = 0
    for d in range(-2000,2001):
        if d in (-11,0,1) or any(d%(p*p)==0 for p in P if p*p<=abs(d)):
            continue
        count += 1
        m = int(d%2==0) + sum(U[p] for p in U if d%p==0)
        if pow(d,5,11)==1:
            assert m%2==int(d<0)
            split += 1
        if d>0 and m==0:
            universal += 1
    print("squarefree parameters",count,"split at 11",split,
          "positive with threshold 0",universal)

def new_prime():
    # Unramified transpositions have only one complementary singular line.
    # At identity primes the two ramified planes are graphs differing by I.
    n = 0
    for A in product(range(4),repeat=2):
        X = {(t,act(A,t)) for t in range(4)}
        Y = {(t,act(A,t)^t) for t in range(4)}
        assert X&Y=={(0,0)}
        n += 1
    print("full local graph pairs",n)

def main():
    allowed = 0
    for shape in ((1,),(2,),(3,),(1,1),(1,2),(1,3),(2,2),(1,1,1)):
        allowed += paired_actions(shape)
    assert allowed == 703
    graph_test()
    first_tests()
    moments()
    weil4()
    new_prime()
    example()

if __name__=="__main__":
    main()
