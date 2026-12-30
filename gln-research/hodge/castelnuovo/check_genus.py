"""Integer checks for the Castelnuovo manuscript, using standard Python.

This exhausts the indicated finite ranges. It checks no geometric input.
"""
from functools import lru_cache
from itertools import product
from math import comb, prod

DATA = {
    5:  ((5,), (5, 3, 2)),
    8:  ((2, 4), (6, 4, 3, 3, 4)),
    9:  ((3, 3), (6, 4, 3, 3, 2)),
    12: ((2, 2, 3), (7, 5, 4, 4, 3, 3, 4)),
    16: ((2, 2, 2, 2), (8, 6, 5, 4, 4, 3, 3, 3, 4)),
}


def A(n, d):
    k, r = divmod(d, n)
    v = DATA[n][1]
    return v[min(r, n-r)] - v[0] + r*(k+1) + n*comb(k+1, 2)


def jump(n, d):
    return A(n, d) - A(n, d-1)


@lru_cache(None)
def mac(j, v):
    """Macaulay's upper bound in degree j+1."""
    if v == 0:
        return 0
    assert j > 0
    i = j
    while comb(i+1, j) <= v:
        i += 1
    return comb(i+1, j+1) + mac(j-1, v-comb(i, j))


@lru_cache(None)
def power_growth(n, j, v):
    powers = (2, 2) + DATA[n][0]
    box = list(product(*(range(a) for a in powers)))
    level = [x for x in box if sum(x) == j]
    if v > len(level):
        return -1
    chosen = set(level[:v])
    return sum(all(x[:i]+(a-1,)+x[i+1:] in chosen
                   for i, a in enumerate(x) if a)
               for x in box if sum(x) == j+1)


def residues(n, h):
    series = DATA[n][1]
    mu = {5: 5, 8: 4, 9: 3, 12: 3, 16: 2}[n]
    assert A(n, n)+A(n, mu)+1 == A(n, n+mu-1)
    assert A(n, 0) == 0 and A(n, 1) == -1
    assert min(jump(n, d) for d in range(2, n+2)) >= 0
    assert min(jump(n, d) for d in range(n+2, 2*n+2)) >= 1
    for a in range(1, n+1):
        for b in range(1, n+1):
            assert A(n, a)+A(n, b)+1 <= A(n, a+b-1)
            assert A(n, a)+A(n, b)+1 <= A(n, a+b)
            if min(a, b) >= 2 and a+b > n+mu:
                assert A(n, a)+A(n, b)+1 < A(n, a+b-1)
        if a < n:
            value = series[min(a, n-a)]
            first = 1 if 2*a < n else 2 if 2*a == n else value-1
            assert jump(n, a) <= first
        assert jump(n, a) <= 3
    for d in range(2*n+1, 4*n+1):
        gap = A(n, d-1)-(A(n, 4*n-d)+4*d-8*n)
        assert gap >= 0 and (d <= 2*n+mu or gap > 0)
    assert 2*n > 3*(h-2)
    for d in range(2, 2*n+2):
        assert jump(n, d) < d and jump(n, d) <= d//n+2
        assert h+A(n, d)-d >= 2
    assert jump(n, n) == 3 and jump(n, n+1) == 0
    assert A(n, 2*n)+A(n, mu)+mu == A(n, 2*n+mu-1)


def short_check(n, h):
    tested, bad = 0, []
    for f in range(n+2):
        q = n+1-f
        for t in range(mac(2, f)+1):
            for u in range(min(2*n-(h-1)-f-t, mac(3, t))+1):
                d = h-1+f+t+u
                tested += 1
                if f+2*t+3*u-1 <= A(n, d-1):
                    continue
                bad.append((d, q))
                assert q >= 5 and n != 5
                if q < h-1:
                    assert 1 <= h-1-q <= 2 and d-n > max(DATA[n][0])
                assert t > power_growth(n, 2, f) or u > power_growth(n, 3, t)
    least = min((d for d, q in bad if q < h-1), default=None)
    assert least == {12: 23, 16: 26}.get(n)
    return tested, len(bad), min((q for d, q in bad), default=0)


def required_increment(n, h, d):
    M, K = n+h-1, d//(2*n)
    for m in range(d+1):
        current, cumulative = m, 0
        for j in range(3, K+5):
            cumulative += current
            current = mac(j, current)
        if M+1+cumulative >= d:
            return m
    raise AssertionError


def upper(n, h, d, m):
    M, K = n+h-1, d//(2*n)
    return (d-h+d-M+max(0, d-M-m)+max(0, d-2*M+1)
            + sum(d-2*n*i+1 for i in range(2, K+1)))


def long_check(n, h):
    gaps = []
    for d in range(2*n+1, 8*n):
        m = required_increment(n, h, d) if d < 6*n else 0
        margin = A(n, d-1) - upper(n, h, d, m)
        assert margin > 0, (n, d, m, margin)
        gaps.append(margin)
        if d >= 6*n:
            assert upper(n, h, d+2*n, 0)-upper(n, h, d, 0) == d+6*n+1
            assert A(n, d+2*n-1)-A(n, d-1) == 2*d+3*n-2
    return min(gaps)


if __name__ == "__main__":
    print("degree  short_cases  before_refinement  minimum_q  long_minimum_gap")
    for n, (degrees, series) in DATA.items():
        h = series[0]
        assert prod(degrees) == n and len(degrees)+4 == h
        residues(n, h)
        row = (*short_check(n, h), long_check(n, h))
        assert row == {5: (23, 0, 0, 3), 8: (89, 7, 5, 4),
                       9: (134, 28, 5, 2), 12: (320, 80, 5, 3),
                       16: (804, 334, 5, 1)}[n]
        print(n, *row)
