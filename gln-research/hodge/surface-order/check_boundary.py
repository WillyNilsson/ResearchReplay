"""Finite exact checks for boundary.tex. Standard Python 3."""
from fractions import Fraction as Q
from math import gcd
from random import Random


def check_farey(r, d):
    a = pow(d, -1, r)
    b = (a*d-1)//r
    c, e = r-a, d-b
    assert a*e-c*b == 1
    assert 0 < a < r and 0 < c < r
    for j in range(1, r):
        # The smallest fraction of denominator j at least d/r
        # must be at least the upper neighbor e/c.
        assert -((-d*j)//r)*c >= j*e


def check_ruling(rng):
    # Compute the two intercepts from intersection arithmetic.
    k = rng.randint(-7, 7)
    p = Q(rng.randint(1, 10), 11)
    q = 1-p
    b = k-p
    x = k-Q(rng.randint(1, 10), 11)
    assert (p/(k-x) == q/(x-k+1)) == (x == b)
    b0, s = Q(rng.randint(-9, 9), 3), Q(rng.randint(-15, 15), 7)
    wm = rng.randint(-10, 7)
    wp = wm+rng.randint(0, 7)
    w = wm+wp

    def neg_real(j):
        return (j-b)**2*w/2 - (j-b)*b0 - s

    a1, a2 = neg_real(k)/p, -neg_real(k-1)/q
    c = a2-a1+wp
    assert c == Q(wp-wm, 2) + s/(p*q)
    ell, d = rng.randint(1, 20), rng.randint(-35, 40)
    # Enumerate weights in the symmetric power with determinant twist.
    mu = max(-d - w - j*wp - (ell-1-j)*wm for j in range(ell))
    nef = d + ell*wm >= 0
    bound = d + ell*wm >= max(0, -c)
    assert bound == (nef and a1+mu <= a2)
    if bound and c <= 0:
        assert a1+mu-a2 <= 0
    if bound and s < 0 < c:
        assert c < Q(wp-wm, 2)
        assert a1+q*c+mu-(a2-p*c) <= 0
        # Verify the two bounds on weights of induced vertex quotients.
        m = rng.randint(1, 20)
        n = rng.randint(0, m)
        assert q*n/(p*m+q*n) <= q
        assert p*n/(q*m+p*n) <= p


if __name__ == "__main__":
    pairs = [(r, d) for r in range(2, 60) for d in range(-60, 61)
             if gcd(r, d) == 1]
    for r, d in pairs:
        check_farey(r, d)
    print("Coprime pairs checked", len(pairs))
    rng = Random(231112)
    for _ in range(12000):
        check_ruling(rng)
    print("Ruling identities checked on 12000 exact inputs.")
