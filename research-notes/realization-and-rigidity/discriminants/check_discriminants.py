"""Finite checks for the middle discriminant argument. Python 3.9 or later.

This tests the linear algebra at exceptional directions and the sign
identities. It does not test a cohomology theory or prove a geometric theorem.
"""
from collections import Counter
from itertools import product
from math import comb


def partitions(m, upper=None):
    if not m:
        yield ()
        return
    for a in range(min(m, upper or m), 0, -1):
        for rest in partitions(m - a, a):
            yield (a,) + rest


def directions(p, length):
    """Projective coefficient vectors, normalized at their first nonzero entry."""
    for pivot in range(length):
        for tail in product(range(p), repeat=length - pivot - 1):
            yield pivot, [0] * pivot + [1] + list(tail)


def rank(rows, p):
    pivots = {}
    for original in rows:
        row = [x % p for x in original]
        for j in range(len(row)):
            c = row[j]
            if not c:
                continue
            if j in pivots:
                row = [(x - c*y) % p for x, y in zip(row, pivots[j])]
            else:
                scale = pow(c, -1, p)
                pivots[j] = [x * scale % p for x in row]
                break
    return len(pivots)


def shifted(polynomial, c, p):
    """Coefficients of the polynomial at T = c + t, using no factorial division."""
    return [sum(a * comb(i, j) * c**(i-j)
                for i, a in enumerate(polynomial) if i >= j) % p
            for j in range(len(polynomial))]


def coeff(series, index):
    return series[index] if 0 <= index < len(series) else 0


def truncated_ratio(num, den, length, p):
    assert den and den[0] % p
    quotient = []
    inv = pow(den[0], -1, p)
    for j in range(length):
        x = coeff(num, j)
        x -= sum(a * coeff(den, j-i) for i, a in enumerate(quotient))
        quotient.append((x * inv) % p)
    return quotient


def test_direction(p, lengths, pivot, direction):
    """Use P_i = (T-c_i)^a. The low dP_i are independent on the base.
    Their omitted top rows may depend on every low row on every branch.
    Compute prepared rows by division of power series, leaving in all
    cross terms. No step reduces to an assumption on the new rank.
    """
    m = sum(lengths)
    base = m - len(lengths)
    vertical = [i for i in range(m) if i != pivot]
    nvars = base + len(vertical)
    offset = 0
    rows = []
    new_sum = 0
    new_roots = 0
    for c, a in enumerate(lengths):
        u = shifted(direction, c, p)
        b = next(i for i, x in enumerate(u) if x)
        j = min(a, b)
        if j:
            new_sum += j
            new_roots += 1
            jets = [[] for _ in range(2*j - 1)]
            for variable in range(nvars):
                dp = [int(variable == offset + i) for i in range(a-1)]
                dp.append(((c + 1)*(variable + 1) + 1) % p
                          if variable < base else 0)
                if variable < base:
                    du = [0] * m
                else:
                    power = vertical[variable - base]
                    du = shifted([0] * power + [1], c, p)
                # G has order j and H has order >= j.
                if b < a:
                    g_unit, h_div = u[j:], [0] * (a-j) + [1]
                    dg, dh = du, dp
                else:
                    g_unit, h_div = [1], u[j:]
                    dg, dh = dp, du
                prepared = truncated_ratio(dg, g_unit, j, p)
                rem = [(coeff(dh, k) -
                        sum(coeff(h_div, i) * prepared[k-i] for i in range(k+1))) % p
                       for k in range(j)]
                for row, value in zip(jets, prepared[:-1] + rem):
                    row.append(value)
            rows.extend(jets)
        offset += a-1
    assert offset == base
    assert new_sum < m
    assert len(rows) == 2*new_sum - new_roots
    assert rank(rows, p) == len(rows), (p, lengths, pivot, direction)
    return new_sum


def test_exceptional():
    counts = Counter()
    for p in (2, 3, 5, 7):
        for m in range(2, 6):
            for lengths in partitions(m):
                if len(lengths) > p:  # Need distinct roots in this prime field.
                    continue
                for pivot, direction in directions(p, m):
                    new_sum = test_direction(p, lengths, pivot, direction)
                    counts[p, new_sum > 0] += 1
        print("F_%d directions, nonempty / empty transformed fibers: %d / %d"
              % (p, counts[p, True], counts[p, False]))
    return sum(counts.values())


def sign(a):
    return -1 if a % 2 else 1


def hasse_real(negative):
    return sign(negative*(negative-1)//2)


def test_signs():
    # The reductions by J on the special side and U on the limit side
    # need not have the same dimension.
    count = 0
    for residual, j, u in product(range(8), repeat=3):
        special = residual + 2*j
        limit = residual + 2*u
        for sigma in range(-10, 11):
            if (special - sigma) % 2:
                continue
            assert sign((special-sigma)//2) == sign(u+j)*sign((limit-sigma)//2)
            count += 1
    for b in range(30):
        for sigma in range(-20, 21):
            if (b-sigma) % 2 == 0:
                assert sign(b)*sign((b+sigma)//2) == sign((b-sigma)//2)
    for u in range(2, 40):
        assert hasse_real(u-2) == -hasse_real(u)
        assert sign(u-2) == sign(u)
    for b1, b2, chi in product(range(0, 20, 2), range(1, 25), range(-5, 15)):
        sigma = 4*chi - (2 - 2*b1 + b2)
        assert sign((b2-sigma)//2) == sign(b2+1)
        for t in range(1 + b2//2):
            d = b2-2*t
            for rho in range(1, d+1):
                assert sign(b2+1)*sign(rho-1) == sign(d-rho)
    return count


if __name__ == "__main__":
    total = test_exceptional()
    signs = test_signs()
    print("passed: %d projective directions, %d two-reduction sign cases"
          % (total, signs))

