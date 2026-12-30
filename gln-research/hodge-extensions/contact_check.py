"""Exact finite checks of punctured lift lengths in characteristic two.

Only the truncation and the approximation equations are tested here.
The general arguments and geometric interpretation are in the notes.
"""
from math import comb


def table(b, n):
    """Minimum effective short degree for each long degree.

    Bits of b are coefficients of the truncation. For each m solve all
    equations on the negative-negative part of the puncture, in F_2.
    Each additional allowed
    coefficient of Q adds one column, making the test a span test.
    """
    assert b >= 0 and b % 2 == 0
    out = [0]*n
    for m in range(n-2, -1, -1):
        target = (b % (1 << n)) >> (m+1)
        span = {}
        h = 0
        while target and h <= m:
            h += 1
            if h > m:
                break
            x = ((b << h) % (1 << n)) >> (m+1)
            while x:
                k = x.bit_length()-1
                if k not in span:
                    span[k] = x
                    break
                x ^= span[k]
            while target and target.bit_length()-1 in span:
                target ^= span[target.bit_length()-1]
        out[m] = h
    return out


def length(b, n):
    # For larger coordinate m, there are two pairs for each short
    # coordinate h<m, but only one on the diagonal h=m.
    return sum(2*h - (h == m+1) for m, h in enumerate(table(b, n)))


def brute(b, n):
    """Enumerate all allowed initial polynomials, with no row elimination."""
    def passes(m, h):
        values = [b]
        for j in range(1, h+1):
            values += [v ^ (b << j) for v in values]
        return any(((x % (1 << n)) >> (m+1)) == 0 for x in values)
    return sum(not passes(max(i, j), min(i, j)) for i in range(n) for j in range(n))


def digit(n):
    v = n-1
    return (v % 2) + 3*sum(((v >> i) & 1) * 4**(i-1) for i in range(1, v.bit_length()))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled.')
    count = 0
    for n in range(1, 10):
        for b in range(0, 1 << n, 2):
            assert length(b, n) == brute(b, n)
            count += 1
    print(count, 'binary truncations tested against exhaustive normalized polynomial choices.')
    catalan = sum(((comb(2*i, i)//(i+1)) % 2) << (i+1) for i in range(128))
    assert catalan == sum(1 << (1 << i) for i in range(8))
    for n in range(1, 130):
        assert length(catalan, n) == digit(n)
    print('Catalan length equals the digit formula through order 129.')
    # The rational series s/(1-s) has every positive coefficient 1.
    for n in range(2, 110):
        assert length((1 << n)-2, n) == 2*n-3
    for degree in range(1, 24):
        assert length(1 << degree, 2*degree+1) == degree*degree
    print('Linear and bounded controls verified.')
    print('Lengths at N = 2^j and 2^j+1 for j=1..7:')
    for j in range(1, 8):
        n = 2**j
        print(n, length(catalan, n), length(catalan, n+1))
