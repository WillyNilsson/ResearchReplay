"""Exact algebra tests for the formal-lift note. Run with Python 3.10+.

These use synthetic rational endomorphisms. They do not prove any geometric
monodromy, crystalline comparison, numerical or algebraicity assertion.
"""
from fractions import Fraction as Q
from math import comb, prod
from itertools import product


def zeros(n):
    return [[0] * n for _ in range(n)]


def unit(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def multiply(a, b):
    return [[sum(x*y for x, y in zip(row, col)) for col in zip(*b)]
            for row in a]


def add(a, b, t=1):
    return [[x+t*y for x, y in zip(u, v)] for u, v in zip(a, b)]


def trace(a):
    return sum(a[i][i] for i in range(len(a)))


def jordan(sizes):
    a = zeros(sum(sizes.values()))
    i = 0
    for x, d in sizes.items():
        for j in range(d):
            a[i+j][i+j] = x
            if j:
                a[i+j-1][i+j] = 1
        i += d
    return a


def solve(a, b):
    m = [list(map(Q, row + [x])) for row, x in zip(a, b)]
    for i in range(len(m)):
        k = next((k for k in range(i, len(m)) if m[k][i]), None)
        if k is None:
            raise ValueError('singular')
        m[i], m[k] = m[k], m[i]
        m[i] = [v / m[i][i] for v in m[i]]
        for k in range(len(m)):
            if i != k:
                m[k] = [x - m[k][i]*y for x, y in zip(m[k], m[i])]
    return [row[-1] for row in m]


def test_crt():
    for a, b, c in product(range(1, 5), range(1, 5), range(1, 4)):
        groups = {2: a, -2: b, 5: c}
        n = a + b + c
        # Coefficients of each jet of g at each eigenvalue.
        p, q = [], []
        for x, size in groups.items():
            for j in range(size):
                p.append([comb(i, j)*x**(i-j) if i >= j else 0 for i in range(n)])
                q.append(int(j == 0 and x == 2))
        g = solve(p, q)
        f = jordan(groups)
        projector = zeros(n)
        for t in reversed(g):
            projector = add(multiply(projector, f), unit(n), t)
        expected = zeros(n)
        for j in range(a):
            expected[j][j] = 1
        assert projector == expected
        assert multiply(projector, projector) == projector
        # An interpolant using only the distinct roots need not work.
        if a > 1:
            linear_on_two = [[Q(y + 2*int(i == j), 4) for j, y in enumerate(row)]
                             for i, row in enumerate(jordan({2: a, -2: b}))]
            assert multiply(linear_on_two, linear_on_two) != linear_on_two
    print('48 rational CRT projectors including repeated roots. '
          'Distinct-root interpolation fails the Jordan-block control.')


def test_trace():
    for n in range(1, 10):
        eye, z = unit(n), zeros(n)
        j = jordan({0: n})
        power, inverse = eye, z
        for i in range(n):
            inverse = add(inverse, power, (-1)**i)
            power = multiply(power, j)
            assert trace(power) == 0
        assert power == z and multiply(add(eye, j), inverse) == eye
    bad = [[1, 0], [0, -1]]
    assert trace(bad) == 0 and trace(multiply(bad, bad)) == 2
    print('9 nilpotent inverse tests. Trace zero alone does not suffice.')
    count = 0
    for parity, k, w in product((0, 1), range(9, 24), range(1, 12)):
        if parity and (k % 2 or w % 2):
            continue
        def dim(r):
            return r * (r + 2*parity - 1) // 2
        assert dim(k+w) - dim(k) - dim(w) == k*w
        # The W block has trace lambda*w + tr(nilpotent).
        assert k*k*w + w*w*k == k*w*(k+w) > 0
        for lam in (Q(0), Q(3, 5), Q(-7)):
            assert k*(lam*w + trace(jordan({0: w}))) - w*lam*k == 0
        count += 1
    print(count, 'parity-compatible dimension and trace-free pairing tests.')


def test_adams():
    for j in range(1, 24):
        values = [prod(2**v - 2**i for v in range(j+1, 2*j+1))
                  for i in range(j, 2*j+1)]
        assert values[0] > 0 and not any(values[1:])
    print('23 Adams weight filters. The input must already vanish below degree j.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled.')
    test_crt()
    test_trace()
    test_adams()
