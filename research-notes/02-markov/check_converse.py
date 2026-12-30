"""Exact local checks for powers.tex and converse.tex using Python 3.

No assertion about a universal bound or an infinite Banach space is
verified by these examples. No third-party packages are needed.
"""
from fractions import Fraction as Q
from itertools import product
from math import comb


def smooth(s):
    return 2 * s**2 if s <= Q(1, 2) else 1 - 2 * (1 - s)**2


def check_potential():
    """Two cuts, with unequal weights. Endpoints q=1 and q=2."""
    grid = tuple(product([Q(i, 4) for i in range(5)], repeat=2))
    w = (1, 2)
    checks = 0
    for bit, z, v in product(product(range(2), repeat=2), grid, grid):
        a = [c * (s - e)**2 for c, s, e in zip(w, z, bit)]
        b = [c * (t - e)**2 for c, t, e in zip(w, v, bit)]
        h = [c * (s - e) * (t - e) for c, s, t, e in zip(w, z, v, bit)]
        jumps = [c * abs(smooth(s) - smooth(t)) for c, s, t in zip(w, z, v)]
        diff1 = sum(b)**2 + 3 * sum(a)**2 - 4 * sum(a) * sum(h)
        diff2 = sum(t*t + 3*s*s - 4*s*r for s, t, r in zip(a, b, h))
        assert sum(jumps)**2 <= 8 * diff1
        assert sum(v*v for v in jumps) <= 8 * diff2
        checks += 2
    return checks


def check_runs():
    """Check the sum over complete runs by enumerating update schedules."""
    checks = 0
    for rate in (Q(1, 5), Q(1, 2), Q(5, 6)):
        for k in range(3, 10):
            # Two-state deterministic flip, d_s^p = s mod 2.
            sums = [Q(0)] * k
            for word in product((0, 1), repeat=k):
                probability = rate**sum(word) * (1-rate)**word.count(0)
                for j, bit in enumerate(word):
                    if bit or 0 not in word[j+1:]:
                        continue
                    length = word.index(0, j+1) - j - 1
                    for cutoff in range(length, k-j-1):
                        sums[cutoff] += probability * (length % 2)
            for cutoff in range(k):
                expected = (k-cutoff-1) * (1-rate)**2 * sum(
                    rate**s * (s % 2) for s in range(cutoff+1)
                )
                assert sums[cutoff] == expected
                checks += 1
    return checks


def check_time_gap():
    """Three-class slack and the three-step witness in powers.tex."""
    a, b = Q(15, 8), Q(25, 8)
    at_one, cross, at_two = 2-a, 1+a-b, 2*a-b
    assert min(at_one, at_two) > 0 and at_one * at_two >= cross**2
    excess = 1 + (b-1)*Q(63, 64)**2 - 3
    assert excess > 0
    return excess


def mul(a, b):
    return tuple(tuple(sum(x*y for x, y in zip(row, col))
                       for col in zip(*b)) for row in a)


def tr(a):
    return tuple(zip(*a))


def column(*args):
    return tuple((x,) for x in args)


def diag(v):
    return ((v[0][0], 0), (0, v[1][0]))


def check_lists():
    """Compare word masses before and after the silent-kernel factor."""
    # v = (3/5, 4/5). S = (3/4)vv^t, A = I + vv^t.
    u = column(Q(3, 5), Q(4, 5))
    p = mul(u, tr(u))
    s = tuple(tuple(Q(3, 4)*x for x in row) for row in p)
    a = tuple(tuple(x + (i == j) for j, x in enumerate(row))
              for i, row in enumerate(p))
    r = mul(a, a)
    one = column(1, 1)
    d = mul(a, column(*(1-sum(row) for row in s)))
    assert mul(a, d) == one
    inv = diag(column(*(1/x for (x,) in d)))
    marks = [((0, Q(1, 11)), (0, 0)), ((Q(1, 13), 0), (0, 0))]
    marks += [tr(marks[0])]
    kill = column(*(1-sum(s[i])-sum(sum(e[i]) for e in marks)
                    for i in range(2)))
    assert all(t > 0 for (t,) in kill)
    new = [mul(inv, mul(a, mul(e, mul(a, diag(d))))) for e in marks]
    start = mul(inv, mul(a, kill))
    mass = diag(column(*(x*x for (x,) in d)))
    for i in range(2):
        assert start[i][0] + sum(sum(e[i]) for e in new) == 1
    assert mul(mass, new[0]) == tr(mul(mass, new[2]))
    assert mul(mass, new[1]) == tr(mul(mass, new[1]))
    checks = 0
    for length in range(7):
        for word in product(range(len(marks)), repeat=length):
            left, right = mul(tr(kill), r), mul(tr(start), mass)
            for e in word:
                left = mul(left, mul(marks[e], r))
                right = mul(right, new[e])
            assert mul(left, kill) == mul(right, start)
            checks += 1
    return checks


def check_degrees():
    """Number of copies per incident edge after pruning a 2d-regular lift."""
    checks = 0
    for d in range(4, 100, 2):
        for degree in range(d, 2*d+1):
            assert comb(degree, d)*d == comb(degree-1, d-1)*degree
            checks += 1
    return checks


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so assertions are active")
    print("Bregman inequalities", check_potential())
    print("Complete-run expectations", check_runs())
    print("Three-step excess", check_time_gap())
    print("Preserved active-word masses", check_lists())
    print("Regularization degree counts", check_degrees())
