"""Finite exact matrix tests for scalar.tex and wall.tex. Python standard library only."""
from fractions import Fraction as Q
from functools import lru_cache
from math import comb, factorial
from itertools import product


def positions(n, m, d):
    return [(d-j, j) for j in range(m) if 0 <= d-j < n]


def inverse(mat):
    n = len(mat)
    B = [[Q(v) for v in row]+[Q(i == j) for j in range(n)]
         for i, row in enumerate(mat)]
    for i in range(n):
        k = next(k for k in range(i,n) if B[k][i])
        B[k], B[i] = B[i], B[k]
        lead = B[i][i]
        B[i] = [v / lead for v in B[i]]
        for k in range(n):
            if k != i and B[k][i]:
                B[k] = [x - B[k][i]*y for x,y in zip(B[k], B[i])]
    return [row[n:] for row in B]


@lru_cache(None)
def level(n,m,d):
    """Change of basis using primitive vectors in the tensor product itself."""
    basis = positions(n,m,d)
    cols = []
    for k in range(len(basis)):
        bottom = [Q(1)]
        for j in range(k):
            bottom.append(-bottom[-1]*Q((k-j)*(m-k+j),(j+1)*(n-1-j)))
        cols.append([sum(a*comb(d-k,u-j)
                         for j,a in enumerate(bottom) if 0 <= u-j <= d-k)
                     for u,_ in basis])
    A = [list(row) for row in zip(*cols)]
    return basis,A,inverse(A)


@lru_cache(None)
def diag(m,r):
    """D_r=(ad f)^r e^r, applied to each coordinate vector."""
    # Current operator sends v_j to vec[j] v_{j+s}.
    vec=[int(j+r<m) for j in range(m)]
    for s in range(r,0,-1):
        vec=[vec[j]*(j+s)*(m-j-s) - j*(m-j)*vec[j-1] for j in range(m)]
    return vec


@lru_cache(None)
def K(m,z):
    lowering = [Q(0)]*m
    for r in range(1,m):
        D=diag(m,r)
        B=sum(z**j * d for j,d in enumerate(D))
        assert B == (1-z)**r*factorial(r)**2*sum(
            z**j * comb(j+r,r)*comb(m-1-j,r) for j in range(m-r))
        assert (B == 0) == (z == -1 and (m-1-r)%2 == 1)
        if B:
            for j in range(1,m):
                lowering[j] += (Q(2*r+1)/((z-1)*B)
                    *j*(m-j)*(D[j]-D[j-1])*z**j)
    return lowering


def p(n,i,z):
    return sum(z**(j-i) for j in range(n))/n


def contract(n,m,z):
    answers=[Q(0)]*n
    ks=K(m,z)
    for d in range(n+m-1):
        basis,A,B=level(n,m,d)
        pp=[p(n+m-1-2*k,d-k,z) for k in range(len(basis))]
        for j,(u,v) in enumerate(basis):
            if u and v+1<m:
                assert basis[j+1] == (u-1,v+1)
                answers[u]+=ks[v+1]*sum(
                    A[j+1][k]*a*B[k][j] for k,a in enumerate(pp))
    target=[i*(n-i) if z != -1 or (n-m)%2==0 else 0 for i in range(n)]
    assert answers == target, (n,m,z,answers,target)
    return len(answers)


def derivative(n,i):
    def moment(N,I):
        return Q(sum((j-I)**2 for j in range(N)),N)
    assert 3*(moment(n+1,i)-moment(n-1,i-1)) == n


def defect(n,mask):
    """The semisimple strings are the pieces formed after cutting links."""
    cuts=[0]+[j for j in range(1,n) if mask>>(j-1)&1]+[n]
    parts=[b-a for a,b in zip(cuts,cuts[1:])]
    S=[i*(d-i) for d in parts for i in range(d)]+[0]
    h=[S[i]-S[i+1] for i in range(n)]
    U=[1-Q(h[i+1]-h[i],2) for i in range(n-1)]
    assert all(not u or i+1 in cuts for i,u in enumerate(U))
    val=sum((i+1)*(n-i-1)*u for i,u in enumerate(U))
    assert val == Q(sum((2*i+1-n)**2 for i in range(n)),2) - sum(S)
    assert val == sum(k*((n-k)-sum(max(0,d-k) for d in parts))
                      for k in range(1,n))
    assert (val>0)==bool(mask)
    return val


def kummer():
    for prime,a,b,count in [(5,-1,0,8),(13,-1,0,8),(13,0,1,12)]:
        assert 1+sum((x**3+a*x+b-y*y)%prime==0 for x,y in product(range(prime),repeat=2))==count
    assert comb(6,2)+64 == 79 and 3*3+64 == 73
    assert 6*defect(2,1) == 6
    for b in [Q(1,2),Q(1),Q(2),Q(7,3)]:
        assert 3*(p(3,1,-b)-1)==-(1+b)**2/b
    for l in range(7,70):
        # z^l Z coefficient and z^{l-1} MZ coefficient of H^l V.
        assert -1+Q(2,l)*l == 1
        assert -l+Q(2,l)*comb(l,2) == -1
        assert 12*(-1-Q(2,l)) < 0


if __name__ == '__main__':
    zs=[Q(-1),Q(-1,2),Q(-2),Q(-3,4),Q(-5,3)]
    print('Exact partial-trace coefficients checked:',
          sum(contract(n,m,z) for m in range(1,12)
              for n in range(1,m+1) for z in zs))
    print('Laurent derivative identities checked:',
          sum(1 for n in range(2,70) for i in range(1,n)
              if derivative(n,i) is None))
    print('Filtered string cuts checked:',
          sum(1 for n in range(1,15) for mask in range(2**(n-1))
              if defect(n,mask)>=0))
    kummer()
    print('Kummer constants and cyclic inverse coefficients checked.')
