"""Exact finite checks for Euler's product. Python 3.10+ standard library.

Run python3 check.py [limit]. No rank calculation or analytic inputs.
"""
from array import array
from fractions import Fraction
from math import isqrt, prod
import sys


def valuation_two(n):
    assert n > 0
    return (n & -n).bit_length() - 1


def factor_table(bound):
    table = array("I", range(bound + 1))
    for p in range(2, isqrt(bound) + 1):
        if table[p] == p:
            for n in range(p*p, bound + 1, p):
                if table[n] == n:
                    table[n] = p

    def factors(n):
        while n > 1:
            p = table[n]
            v = 0
            while n % p == 0:
                v += 1
                n //= p
            yield p, v

    return factors


def locally_soluble(n, factors):
    if n <= 1 or n % 8 == 0 or any(p % 4 == 3 for p, _ in factors(n)):
        return False
    if n % 2 == 0:
        return True
    j = valuation_two(n - 1)
    return (n-1) >> j & 3 == (3 if j == 3 else 1)


def symbol_bit(a, q):
    r = pow(a, (q-1)//2, q)
    assert r in (1, q-1) and q > 2
    return int(r != 1)


def system(n, primes, factors):
    for q, e in factors(n-1):
        if q == 2 or (q % 4 == 3 and e % 2 == 0):
            continue
        row = sum(symbol_bit(p, q) << i for i, p in enumerate(primes))
        yield row, int(q % 4 == 3)
    if n % 4 == 0:
        yield 1 << primes.index(2), 1
    elif n % 2:
        j = valuation_two(n-1)
        if j >= 3:
            yield sum((p % 8 == 5) << i for i, p in enumerate(primes)), int(j == 3)


def number_classes(n, primes, factors):
    pivots = {}
    for mask, sign in system(n, primes, factors):
        while mask:
            i = mask.bit_length()-1
            if i not in pivots:
                pivots[i] = mask, sign
                break
            row, bit = pivots[i]
            mask ^= row
            sign ^= bit
        if not mask and sign:
            return 0
    return 1 << (len(primes)-len(pivots))


def direct_classes(n, primes, factors):
    """Enumerate classes separately and check allowed local residues."""
    for r in range(1 << len(primes)):
        d = prod(p for i, p in enumerate(primes) if r >> i & 1)
        if n % 4 == 0 and d % 2:
            continue
        if n % 2:
            j = valuation_two(n-1)
            if (j == 3 and d % 8 != 5) or (j >= 4 and d % 8 != 1):
                continue
        ok = True
        for q, e in factors(n-1):
            if q <= 2:
                continue
            s = pow(d, (q-1)//2, q)
            if (q % 4 == 1 and s != 1) or (q % 4 == 3 and e % 2 and s != q-1):
                ok = False
        if ok:
            yield d


def small_witnesses():
    f = Fraction
    witnesses = {(1+x*x)*(1+y*y): (x, y)
                 for x in range(14) for y in range(x+1)
                 if 1 < (1+x*x)*(1+y*y) < 194}
    witnesses.update({
        53: (f(12, 5), f(34, 13)), 58: (7, f(2, 5)), 68: (7, f(3, 5)),
        146: (f(12, 5), f(59, 13)), 148: (7, f(7, 5)),
        149: (f(84, 13), f(134, 85)), 178: (7, f(8, 5)),
        181: (f(12, 5), f(66, 13)),
    })
    for n, (x, y) in witnesses.items():
        assert (1+x*x)*(1+y*y) == n
    return witnesses


def check_194():
    # Points of tangency and the two eliminated conics, T normalized to one.
    assert 5**2 + 13**2 == 194 and 194*2**2 + 31**2 == 193*3**2
    assert 4**2 + 9**2 == 97 and 11**2 + 2*6**2 == 193
    for d in (1, 2):
        tested = 0
        for u in range(64):
            for z in range(64):
                if (u*u+1-d*z*z) % 64:
                    continue
                for w in range(64):
                    if (z*z+w*w-194//d) % 64:
                        continue
                    assert (u*u + d*w*w - 193) % 64 == 0
                    assert ((194//d)*u*u + w*w - 193*z*z) % 64 == 0
                    if d == 1:
                        assert u % 4 == 0 and z % 8 in (1, 7) and w % 8 in (1, 7)
                        zz = z if z % 8 == 1 else -z
                        ww = w if w % 8 == 1 else -w
                        assert (194 + 5*zz + 13*ww) % 32 == 20
                        assert (579*zz + 388*u + 31*ww) % 16 == 2
                    else:
                        assert (97-4*z-9*w) % 4 == 1
                        assert 6 in {(193+s*(11*u+12*w)) % 8 for s in (1, -1)}
                    tested += 1
        assert tested
        print(f"194, d={d}: all {tested} normalized triples modulo 64 checked")


def main(limit):
    assert limit >= 194 and __debug__
    factors = factor_table(limit)
    represented = small_witnesses()
    check_194()
    short, short2 = set(), set()
    local, lifts = 0, 0
    for n in range(2, limit+1):
        if not locally_soluble(n, factors):
            continue
        local += 1
        primes = [p for p, _ in factors(n)]
        count = number_classes(n, primes, factors)
        lifts += count > 0
        if n <= 10000:
            ds = sorted(direct_classes(n, primes, factors))
            assert count == len(ds)
            if n == 194:
                assert ds == [1, 2, 97, 194]
        if n <= 194:
            short.add(n)
            if count:
                short2.add(n)
    assert short == set(represented) | {89, 106, 116, 194}
    assert short2 == set(represented) | {194}
    for n, q in [(89, 11), (106, 7), (116, 23)]:
        assert (n-1) % q == 0 and (n-1) % (q*q) and q % 4 == 3
        assert all(symbol_bit(p, q) == 0 for p, _ in factors(n))
    print("Explicitly represented, 1 < N < 194:", *sorted(represented))
    print(f"Through {limit} excluding 1: {local} locally soluble, "
          f"{lifts} with a compatible local squareclass")
    print("The last count is not a count of rationally soluble curves.")


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 10000)
