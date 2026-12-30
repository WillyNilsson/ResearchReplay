"""Exact local checks for the ordered charts in linear-cotype.tex.

These check finite lift and word identities only. The dual tests
refer to the earlier version linked in the paper. No Ramsey bound,
Banach space estimate or theorem is verified by this program.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import product


def inverse(letter, degree):
    return (letter + degree // 2) % degree


def lift(s, d, x):
    """The two-piece affine lift in Section 3, with inverse letters."""
    u, v = Q(s, d), Q(inverse(s, d), d)
    if s < d // 2:
        a, b, offset, first, last = v, u+Q(1, d)-1, Q(1, d), d-1, Q(1, d-1)
    else:
        a, b, offset, first, last = v+Q(1, d)-1, u, Q(d-1, d), Q(1, d-1), d-1
    j, y = divmod(x-a, 1)
    return b+j+first*min(y, offset)+last*max(0, y-offset)


def check_mass():
    count = 0
    for d, steps in product((4, 6, 8, 10), (1, 2, 5, 10)):
        m = steps*d
        grid = [Q(2*i+1, 2*m) for i in range(m)]
        signed = Counter()
        for s in range(d):
            points = [lift(s, d, x) for x in grid]
            assert all(lift(inverse(s, d), d, z) == x
                       for x, z in zip(grid, points))
            assert all(lift(s, d, x+1) == z+1
                       for x, z in zip(grid, points))
            assert sum(s <= d*(z % 1) < s+1 for z in points) == m-steps
            signed.update(z % 1 for z in points)
            signed.subtract(grid)
            count += m
        # The discrepancy is the largest absolute prefix of signed masses.
        total = 0
        for x in sorted(signed):
            total += signed[x]
            assert abs(total) <= 4*d
        assert total == 0
    return count


def check_words():
    theta = Q(1, 8)
    d = 4
    count = 0

    def move(word, x):
        for s in reversed(word):
            x = lift(s, d, x)
        return x

    for k in range(1, 7):
        for w in product(range(d), repeat=k):
            y = move(w, theta)
            backward = tuple(inverse(s, d) for s in reversed(w))
            assert move(backward, y) == theta
            assert abs(y + move(backward, theta) - 2*theta) <= 1
            for i in range(k):
                # Exercise a worst-direction letter change at position i.
                altered = w[:i] + (inverse(w[i], d),) + w[i+1:]
                assert abs(y - move(altered, theta)) <= 5
            count += 1
    return count


def check_divergence():
    """Cancel all interior terms of the dual test before any norm estimate."""
    count = 0
    d = 4
    for periods in range(1, 101):
        balance = Counter()
        for s in (0, 1):
            t = inverse(s, d)
            left, right = Q(s, d), Q(s+1, d)
            for j in range(periods):
                balance[left+j] += 1
                balance[right+j] -= 1
                balance[lift(t, d, left+j)] -= 1
                balance[lift(t, d, right+j)] += 1
            theta = Q(1, 8)
            moved = lift(s, d, theta)
            assert left <= moved % 1 < right
            kept = sum(0 <= j + moved < periods for j in range(periods))
            assert kept >= periods-2
        expected = Counter({0: 1, periods: -1})
        for t in (2, 3):
            expected[Q(t, d)+periods] += 1
            expected[Q(t, d)] -= 1
        assert {k: v for k, v in balance.items() if v} == dict(expected)
        count += 1
    return count


def bump(x, m, d, backwards=False):
    """The modified lift F in section 5 or its inverse."""
    j = (x + Q(1, 2)) // 1
    u = x - j
    if j % m:
        if backwards and -d/2 <= u <= 2*d:
            return j - d + Q(4, 5) * (u + d/2)
        if not backwards and -d <= u <= d:
            return j - d/2 + Q(5, 4) * (u + d)
    j, u = divmod(x, 1)
    if backwards:
        return j + max(u/2, 2*u-1)
    return j + min(2*u, (1+u)/2)


def check_bumps():
    """Check both inverse rules at seams and iterated block compression."""
    checks = markers = 0
    for m, k in product(range(2, 12), (4, 6, 8, 12, 24)):
        d = Q(1, 2**k)
        steps = 4*m*(k+2)
        for j in range(-m, m+1):
            for e in (-2*d, -d, -d/2, Q(0), d/2, d, 2*d, Q(1, 3), Q(2, 3)):
                x = j + e
                y = bump(x, m, d)
                assert x <= y <= x+1
                assert bump(y, m, d, True) == x
                assert bump(bump(x, m, d, True), m, d) == x
                assert bump(x+m, m, d) == y+m
                checks += 1
        for j in range(m):
            x = j + Q(1, 2)
            for _ in range(steps):
                x = bump(x, m, d)
            assert m - Q(1, 4) < x < m
            markers += 1
    return checks, markers


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run Python without -O so assertions are enabled.")
    print("grid points with letter choices:", check_mass())
    print("words of lengths one to six:", check_words())
    print("dual cancellation identities:", check_divergence())
    print("seam checks and terminal markers", check_bumps())
