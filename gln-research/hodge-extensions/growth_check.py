"""Exact finite checks for the growth note. Python 3.9+, no packages.

These are restricted tensor systems. They do not test D on a variety.
"""
from collections import Counter
from fractions import Fraction
from math import comb, isqrt


def test_bound(h, a, nxt, b, m):
    # There is a discrepancy already at level a = 1 (letter a here is a_m).
    delta = Fraction(b*b*a - nxt, a)
    assert 0 <= delta <= Fraction(28 * b**4, m)
    assert h*h*24**2*b**4 >= m*a*a
    if delta:
        k = 1
        while 2*k*k*delta < 1:
            assert h >= (k+1)*(a - 2*k*k*(b*b*a - nxt))
            k += 1


def cone():
    # V has weights 0 and 1. Keep all nonnegative shifts in End.
    # Vandermonde's identity gives a_m = binom(2m,m).
    for m in list(range(1,201)) + [1000, 10000, 40000]:
        a = comb(2*m,m)
        nxt = a * (4*m+2) // (m+1)
        h = (4**m + a)//2
        test_bound(h,a,nxt,2,m)
        if m <= 25:
            counts = [comb(m,j) for j in range(m+1)]
            assert a == sum(x*x for x in counts)
            assert h == sum(sum(counts[:j+1])*x for j,x in enumerate(counts))
        if m in (1, 100, 10000, 40000):
            print("Two weights, m =",m, "ratio scaled by 10^6 and divided by sqrt(m) =",
                  h*10**6 // (a*isqrt(m)))


def quadric():
    # Six hyperplane powers, remaining hyperplane products, and u,uz.
    letters = Counter({(0,0):1,(1,0):2,(2,0):2,(3,0):2,(4,0):2,
                       (5,0):1,(2,-1):1,(3,1):1})
    words = Counter({(0,0):1})
    previous = None
    for m in range(1,27):
        fresh = Counter()
        for (c,t),n in words.items():
            for (dc,dt),w in letters.items():
                fresh[c+dc,t+dt] += n*w
        words = fresh
        assert sum(words.values()) == 12**m
        # Count all endomorphisms of codimension shift zero, then retain
        # exactly the nonnegative auxiliary shifts. Count the radical separately.
        a = h = total = 0
        for c in range(5*m+1):
            prefix = 0
            for t in range(-m,m+1):
                count = words[c,t]
                a += count*count
                prefix += count
                h += prefix*count
            total += prefix*prefix
        assert h*2 == a+total
        if previous:
            test_bound(*previous,a,12,m-1)
        previous = (h,a)
        if m in (1,4,9,16,25):
            print("Quadric, m =",m, "ratio scaled by 10^6 and divided by sqrt(m) =",
                  h*10**6 // (a*isqrt(m)))
        if m == 1:
            assert (h,a,total) == (24,20,28)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions.")
    assert Fraction(2*3*5,4) + Fraction(3*5,2) == 15
    cone()
    quadric()
    print("All checks passed for the two restricted systems.")
