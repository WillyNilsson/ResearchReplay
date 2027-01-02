"""Exact finite checks of the local projection and Chern calculations.

Use Python 3.9 or later. These sample finite-dimensional calculations do
not check any geometric comparison theorem or a presentation of cobordism.
"""

from collections import Counter
from itertools import product
from math import comb, factorial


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


def test_direction(p, codim, lengths, pivot, direction):
    """Test exceptional first variations on a model with P_i = (T-t_i)^a.
    Omitted top rows in dP_i depend on all low rows simultaneously."""
    m = sum(lengths)
    blocks = [direction[j*m:(j+1)*m] for j in range(codim)]
    base = m - len(lengths)
    vertical = [i for i in range(codim*m) if i != pivot]
    nvars = base + len(vertical)
    offset = 0
    rows = []
    new_sum = 0
    new_roots = 0
    for root, a in enumerate(lengths):
        series = [[0] * a + [1]] + [shifted(u, root, p) for u in blocks]
        orders = [next((n for n, x in enumerate(f) if x), m + 1)
                  for f in series]
        j = min(orders)
        chosen = orders.index(j)
        if j:
            new_sum += j
            new_roots += 1
            jets = [[] for _ in range((codim+1)*j - 1)]
            for variable in range(nvars):
                dp = [int(variable == offset + i) for i in range(a-1)]
                dp.append(((root + 1)*(variable + 1) + 1) % p
                          if variable < base else 0)
                derivatives = [dp] + [[] for _ in blocks]
                if variable >= base:
                    b, power = divmod(vertical[variable-base], m)
                    derivatives[1+b] = shifted([0] * power + [1], root, p)
                # G has order j. Each other H has order >= j.
                prepared = truncated_ratio(derivatives[chosen],
                                           series[chosen][j:], j, p)
                values = prepared[:-1]
                for h, dh in enumerate(derivatives):
                    if h == chosen:
                        continue
                    h_div = series[h][j:]
                    for k in range(j):
                        correction = sum(coeff(h_div, i) * prepared[k-i]
                                         for i in range(k+1))
                        values.append((coeff(dh, k) - correction) % p)
                assert len(values) == len(jets)
                for row, value in zip(jets, values):
                    row.append(value)
            rows.extend(jets)
        offset += a-1
    assert offset == base
    assert new_sum < m
    assert len(rows) == (codim+1)*new_sum - new_roots
    assert rank(rows, p) == len(rows), (p, lengths, pivot, direction)
    return new_sum


def test_exceptional():
    total = 0
    for p, codim, m in ((2, 2, 4), (3, 2, 4), (5, 2, 3),
                        (2, 3, 4), (3, 3, 3), (2, 4, 3)):
        counts = Counter()
        for lengths in partitions(m):
            if len(lengths) > p:  # Need distinct roots in this prime field.
                continue
            for pivot, direction in directions(p, m*codim):
                n = test_direction(p, codim, lengths, pivot, direction)
                counts[n] += 1
        print("p=%d c=%d m=%d, new length counts" % (p, codim, m),
              sorted(counts.items()))
        total += sum(counts.values())
    return total


def test_chern():
    """Multiply the virtual Koszul Chern polynomial with integer arithmetic.
    Compute coefficients only through degree c, then compare the identities.
    """
    count = 0
    for c in range(1, 11):
        cases = [list(range(1, c + 1)), [1]*c, [-1]*c,
                 [(-1)**i * (i+2) for i in range(c)], [0]+[1]*(c-1)]
        for roots in cases:
            series = [1] + [0]*c
            for subset in product((0, 1), repeat=c):
                u = sum(x*b for x, b in zip(roots, subset))
                if sum(subset) % 2:
                    # Division by 1 - u*t.
                    for j in range(1, c+1):
                        series[j] += u*series[j-1]
                else:
                    for j in range(c, 0, -1):
                        series[j] -= u*series[j-1]
            top = (-1)**(c-1) * factorial(c-1)
            for x in roots:
                top *= x
            assert series == [1] + [0]*(c-1) + [top]
            count += 1
    return count


if __name__ == "__main__":
    total = test_exceptional()
    chern = test_chern()
    print("passed: %d projective directions and %d Chern tests" % (total, chern))

