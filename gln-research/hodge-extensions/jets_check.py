"""Finite checks for jets.tex, curve.tex and windows.tex, using exact integers.
These test particular equations and the bookkeeping. They cannot establish
spreading, the vanishing statements, or either conjecture.
"""
from itertools import product
from math import comb, gcd
from fractions import Fraction


def tower():
    # Compute in F_p[t]/t^N, using a sparse polynomial.
    def square(z, p, n):
        y = {}
        for (i, a), (j, b) in product(z.items(), repeat=2):
            if i+j < n:
                y[i+j] = (y.get(i+j, 0) + a*b) % p
        return {k: v for k, v in y.items() if v}
    count = 0
    for p, h in product((2, 3, 5, 23), range(1, 13)):
        for n in (2, 2**h-1, 2**h, 2**h+1, 2**h+3):
            z = {1: 1} if n > 1 else {}
            for _ in range(h):
                z = square(z, p, n)
            assert bool(z) == (n > 2**h)
            count += 1
    print(count, 'nilpotence tests in truncated polynomial rings at the sharp thresholds.')
    # An r+1 minor can vanish on the reduced point but remain nonzero.
    for p in (2, 3, 5):
        mod = p*p
        # diag(1,p) over Z/p². Its determinant p is nilpotent but nonzero.
        assert p % mod != 0 and p*p % mod == 0
        # Null-homotopies of multiplication by f on [R --d--> R]
        # occur exactly for f in (d), including on nonreduced rings.
        for d in range(mod):
            cokernel_order = gcd(d, mod)
            for f in range(mod):
                assert (f % cokernel_order == 0) == any((d*h-f) % mod == 0 for h in range(mod))
    print('Nonreduced minors and two-term multiplication homotopies checked modulo 4, 9 and 25.')


def triangular():
    # h1^j h2^u on a test product of projective spaces has Hilbert
    # polynomial equal to the u-th derivative of the binomial
    # polynomial after passage from powers of 1−O(−1) to logarithms.
    # We compute the logarithm substitution explicitly rather than
    # assuming the diagonal leading coefficients.
    tests = 0
    for j in range(2, 12):
        log = [Fraction()] + [Fraction(1, a) for a in range(1, j+1)]
        def mult(a, b):
            return [sum(a[i]*b[k-i] for i in range(k+1)) for k in range(j+1)]
        powers = [[1] + [0]*j]
        for _ in range(j):
            powers.append(mult(powers[-1], log))
        def evaluate(a, t):
            return sum(c*(-1)**i * comb(l, i)*comb(t+j-i, j)
                       for l, c in enumerate(a) for i in range(l+1))
        for u in range(j+1):
            values = [evaluate(powers[j], t)*evaluate(powers[u], t)
                      for t in range(j+3)]
            for _ in range(j-u):
                values = [b-a for a, b in zip(values, values[1:])]
            assert all(y == 1 for y in values)
            tests += 1
    print(tests, 'logarithmic K-theory Hilbert corrections, exact leading finite differences.')


def exponents():
    e = 1
    old_list, new_list = [], []
    for d in range(2, 101):
        e = 2 + (d-2)*e
        k = d//2
        a = (k+1) * 2**(k - 1 + d%2)
        b = max([d] + [min(r*2**(d-r), (d-r)*2**r)
                       for r in range(1, d) if 2*r != d])
        assert a == b
        assert (2*a == d*e) if d == 2 else (2*a < d*e)
        if d <= 8:
            old_list.append(d*e)
            new_list.append(2*a)
    assert old_list == [4, 12, 40, 160, 780, 4564, 31312]
    assert new_list == [4, 8, 12, 24, 32, 64, 80]
    print('Exponent envelopes checked in dimensions 2 through 100.')
    print('Previous sufficient powers for D=2..8:', old_list)
    print('Cohomology sufficient powers for D=2..8:', new_list)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled.')
    tower()
    triangular()
    exponents()
