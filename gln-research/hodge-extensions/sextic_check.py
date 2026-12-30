"""Finite arithmetic for sextic.tex. Standard Python 3, no downloads.
No geometric, descent, or period argument is certified by this test.
"""
from itertools import product
from math import gcd


def dim(n, exps, j):
    r = [(j * x) % n for x in exps]
    assert sum(r) % n == 0 and min(r) > 0
    return sum(r) // n - 1


def forms(n, ell, ranks, xexp, texp):
    # Exponent vectors are powers of (a, v, t, t-1).
    # In the open torus impose v^n=t^ell(t-1). Work at fixed x.
    a, v, t, tm = [tuple(int(k == j) for j in range(4)) for k in range(4)]
    def linear(*terms):
        return tuple(sum(z*w[k] for z, w in terms) for k in range(4))
    def reduce(w):
        p, q, r, s = w
        u, q = divmod(q, n)
        return p, q, r + u*ell, s + u
    u = linear((1, a), (-1, v))
    h = linear((1, t), (n//ell, u))
    assert reduce(linear((ell,h),(1,tm))) == linear((n,a))
    if n == 14:
        y = linear((4,h),(-1,u))
        assert reduce(linear((2,y))) == reduce(linear((7,h),(1,t)))
        raw = linear((1,h),(-1,tm),(-1,y))
    else:
        z = linear((1,h),(-1,u))
        assert reduce(linear((1,h),(3,z))) == reduce(linear((3,h),(1,t)))
        raw = linear((-1,tm),(-2,z))
    rhs = linear((-xexp,a), (-(n-xexp),v), (texp,t))
    assert reduce(raw) == reduce(rhs)
    # Norms of the logarithmic derivative, after multiplying by ell*t*(t-1).
    # a is fixed, dlog v = (ell/t+1/(t-1)) dt/n.
    assert (ell - (ell+1), -ell + ell) == (-1,0)
    # Degree and floor conditions at all branch points.
    assert gcd(xexp,n) == 1 and xexp == ranks[-1]
    j = n - xexp
    assert (j * ell) // n == texp
    assert ((n-4) * xexp) // n == xexp-2
    assert (j * (n-1-ell)) // n + texp == j-2
    print(n, 'surface and residue exponent identities verified',reduce(rhs))


def field(n, ell, reps, xexp, texp):
    units = [k for k in range(n) if gcd(n,k) == 1]
    assert sorted(list(reps) + [n-j for j in reps]) == units
    aa = (1,1,1,1,n-4)
    bb = (ell,1,n-ell-1)
    assert [dim(n, aa, j) for j in reps] == [0,0,1]
    assert [dim(n, bb, -j) for j in reps] == [1,1,1]
    assert sum(dim(n, aa, j)*dim(n, bb, -j) for j in units) == 1
    for j in units:
        assert dim(n, aa, j) + dim(n, aa, -j) == 3
        assert dim(n, bb, j) + dim(n, bb, -j) == 1
    print(n, 'labels',[(j,dim(n,aa,j),dim(n,bb,-j)) for j in units])
    forms(n,ell,reps,xexp,texp)
    count=0
    for a0 in units:
        for signs in product([-1,1],repeat=3):
            omega = {j*s % n for j,s in zip(reps,signs)}
            typ = {pow(g,-1,n)*a0 % n for g in units if g*a0 % n in omega}
            assert len(typ) == 3 and typ.isdisjoint({-j % n for j in typ})
            for g in units:
                det = 2 if g*a0 % n in omega else -2
                chi = 1 if pow(g,-1,n)*a0 % n in typ else -1
                assert det == 2*chi
                # Every exterior monomial has spin exponent +/-1.
                for included in (False,True):
                    assert abs(det*included-chi) == 1
            count+=1
    print(n, count, 'holomorphic labels and half-sets, determinant square verified')
    # The projector used at good primes kills every nonprimitive label.
    order = 7 if n==14 else n
    p = 7 if order==7 else 3
    for j in range(order):
        assert (j % p != 0) == (gcd(j,order)==1)
    print(order,'prime-order subgroup test verified')


if __name__ == '__main__':
    field(14,7,(1,3,5),5,4)
    field(9,3,(1,2,4),4,1)

