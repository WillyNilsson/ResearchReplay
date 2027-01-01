#!/usr/bin/env python3
"""Finite arithmetic checks for the six-site separation.

Uses only standard Python 3.10+ and exact rational inequalities.
These checks do not prove the product inequality or spectral gluing.
"""

from fractions import Fraction as Q
from itertools import product
from math import isqrt


R = 10**12
nu = Q(1, R)
delta = 4*nu
eps = Q(1, 10**5)
sites = (1, 2, 3, 4)
edges = ((1, 2), (1, 3), (2, 3), (2, 4))
P = {1: Q(2), 2: Q(-1, 2), 3: Q(-1, 2), 4: Q(1)}


def sqrt_bounds(x, digits=64):
    x = Q(x)
    s = 10**digits
    m = isqrt(x.numerator*s*s//x.denominator)
    lo, hi = Q(m, s), Q(m+1, s)
    assert 0 <= lo and lo**2 <= x < hi**2
    return lo, hi


def lower(x):
    return sqrt_bounds(x)[0]


def upper(x):
    return sqrt_bounds(x)[1]


def finite_spine():
    t = {e: sum(P[i] for i in e)/2 for e in edges}
    assert max(map(abs, t.values())) == Q(3, 4)
    assert (P[1]+P[4])/2 == Q(3, 2)
    k = {i: sum(1-t[e]**2 for e in edges if i in e)/2 for i in sites}
    ell = {i: -sum(t[e] for e in edges if i in e) for i in sites}
    assert min(k.values()) == Q(7, 16)
    assert sum(k.values()) == Q(41, 16)
    alpha = (41+25*nu)/(16*R)
    scale = 64*R*R
    assert (alpha*scale).denominator == (nu*scale).denominator == 1
    lhs = Q(0)
    for i in sites:
        deg_i = sum(i in e for e in edges)
        total = deg_i+k[i]/R**2+nu*(i in (1, 4))
        A, B = (total+ell[i])/2, (total-ell[i])/2
        assert min(A, B) > 0
        assert all((c*scale).denominator == 1 for c in (A, B))
        lhs += A*upper(R*R+(P[i]+1)**2)
        lhs += B*upper(R*R+(P[i]-1)**2)
    rhs = 2*alpha+sum(lower(4*R*R+(P[i]-P[j])**2) for i, j in edges)
    # The crossing for tips 1 and 4 is clipped to b.
    rhs += nu*sum(lower(R*R+(P[i]-1)**2) for i in (1, 4))
    assert (rhs-lhs)*scale > Q(799, 100)
    print("Finite spine violates the integer-scaled test by more than 7.99.")


def margins():
    M = 24
    beta = 1-M*M*nu**2
    assert Q(41, 8)+25*nu/8 < 6
    assert (2*M*M+M)*Q(41, 16) < 3100
    assert Q(25, 8)+3100*nu < Q("3.13")
    assert Q(25, 8)*nu+3100*nu**2 < delta
    zerr = upper(22*delta/Q(7, 16))+(M+M*M)*nu**2
    assert zerr < 2*eps
    low, high = 1-2*eps, 1+2*eps
    assert 2*beta/(high+M*nu**2) > 2-10*eps
    assert 2/low < 2+10*eps
    pairerr = delta/eps+eps*(2+10*eps)/2
    assert pairerr < Q(11, 10)*eps
    assert pairerr+Q(3, 4)*10*eps < 10*eps
    assert (Q(3, 2)+1)*10*eps < 30*eps
    assert 2*high*3+9*nu**2+1 < 10
    assert 10/low+delta < 12
    assert low-12*nu**2 > Q("0.99")
    assert high+12*nu**2 < Q("1.01")
    assert 2*upper(6*delta) < eps
    mag = upper(5*delta)/Q("0.99")+25*nu
    assert mag < 6*eps/10 and mag+2*eps/low < 3*eps
    same = upper(5*delta)/2+48*delta+10*delta
    assert same < 3*eps/10 and 3*eps+2*same/low < 4*eps
    assert 4*eps+Q(3, 4)*4*eps/low < 10*eps
    final = eps/Q("0.99")+25*eps+2*eps/low
    assert final < 30*eps
    assert 1-2*(final+4*nu) > Q("0.99")
    assert Q("0.99")**4 > Q("0.95")
    assert 3-60*eps+Q("0.95")/Q("4.04") > Q("3.13")
    print("Near-equality, signed projection and bridge margins passed.")


def coordinate_tests():
    checked = 0
    same_sign = 0
    # Scaling by four turns each parameter t into an integer T.
    # An additional branch overlap is possible when the projections agree.
    for lam in range(5):
        allowed = range(-lam, lam+1)
        for s, u, h, k, T in product(allowed, allowed, (0, 1, 4, 17),
                                     (0, 1, 4, 17), range(-4, 5)):
            U = s+(h if s >= 0 else -h)
            V = u+(k if u >= 0 else -k)
            X, Y = 4*U-T*lam, 4*V-T*lam
            H, K = 4*h+abs(4*s-T*lam), 4*k+abs(4*u-T*lam)
            assert (H-abs(X))**2 <= 64*h*(lam-abs(s))
            assert (K-abs(Y))**2 <= 64*k*(lam-abs(u))
            comparison = (2*(4-T)*(h+lam+s)**2
                          + 2*(4+T)*(h+lam-s)**2
                          - (16-T*T)*lam**2)
            assert comparison-H**2 == 8*h*(4*lam-T*s-abs(4*s-T*lam))
            assert comparison-H**2 >= 8*h*(4-abs(T))*(lam-abs(s))
            for overlap in range(1+(min(h, k) if s == u else 0)):
                d = 4*(h+k+abs(s-u)-2*overlap)
                W = H+K-d
                assert W >= 0
                checked += 1
                if X*Y > 0 and abs(T) <= 3:
                    # Clear denominators in the same-sign estimate.
                    loss = h*(lam-abs(s))+k*(lam-abs(u))
                    assert 2*lam*min(abs(X), abs(Y)) <= (
                        lam*W + 32*loss + W*(H+K))
                    same_sign += 1
    print(f"Checked {checked} tree configurations and {same_sign} same-sign bounds.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for the checks.")
    finite_spine()
    margins()
    coordinate_tests()
