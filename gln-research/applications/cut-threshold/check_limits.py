#!/usr/bin/env python3
"""Independent stress tests of the two-route inequality.
All verdicts use 160-bit fixed-point outward bounds and exact radicals.
The displayed final approximations are only for readability.  The segment
distance is used in the random tests. All explicit failures also lie in
the book itself, as verified by the three chord intersections.
"""
from math import isqrt
from fractions import Fraction as Q
import random

if not __debug__:
    raise RuntimeError("Enable Python assertions for this check.")

rng = random.Random(5232919)
P = 1 << 160


def root(x, h):
    a = (x * x + h * h) * P * P
    b = isqrt(a)
    return b, b + (b * b != a)


def costs(D, I, J, K):
    pts = (I, J, K)

    def plus(a, b):
        return a[0] + b[0], a[1] + b[1]

    a = [root(x, h) for x, h in pts]
    b = [root(x - D, h) for x, h in pts]

    def d(i, j):
        x, h = pts[i]
        y, k = pts[j]
        m = x * k + y * h
        if m < 0:
            return plus(a[i], a[j])
        if m > D * (h + k):
            return plus(b[i], b[j])
        return root(x - y, h + k)

    return a, b, [d(0, 1), d(0, 2), d(1, 2)]


def interval(D, I, J, K, m, n, u, v):
    # c=m/n and l=u/v
    a, b, e = costs(D, I, J, K)

    def bound(y):
        return (
            (n * u + (m - n) * v) * a[0][y]
            + n * u * b[0][y]
            + m * v * a[1][y]
            + n * v * (b[1][y] + a[2][y] + b[2][y])
            - n * u * D * P
            - m * v * e[0][1 - y]
            - n * v * (e[1][1 - y] + e[2][1 - y])
        )

    return bound(0), bound(1)


D = 10**8
cs = [
    (2, 1),
    (3, 2),
    (4, 1),
    (101, 100),
    (11, 10),
    (101, 1),
    (10001, 1),
    (10001, 10000),
]


def zero(D, I, J, K, m, n, u, v):
    pts = (I, J, K)
    a = [x * x + h * h for x, h in pts]
    b = [(x - D) ** 2 + h * h for x, h in pts]
    terms = [
        ((n * u + (m - n) * v), a[0]),
        (n * u, b[0]),
        (m * v, a[1]),
        (n * v, b[1]),
        (n * v, a[2]),
        (n * v, b[2]),
        (-n * u, D**2),
    ]
    for i, j, coeff in [(0, 1, -m * v), (0, 2, -n * v), (1, 2, -n * v)]:
        x, h = pts[i]
        y, k = pts[j]
        t = x * k + y * h
        if t < 0:
            terms.extend([(coeff, a[i]), (coeff, a[j])])
        elif t > D * (h + k):
            terms.extend([(coeff, b[i]), (coeff, b[j])])
        else:
            terms.append((coeff, (x - y) ** 2 + (h + k) ** 2))
    accum = {}
    for coeff, t in terms:
        if not t:
            continue
        for z in accum:
            root = isqrt(t * z)
            if root * root == t * z:
                accum[z] += coeff * Q(root, z)
                break
        else:
            accum[t] = Q(coeff)
    return not any(accum.values())


count = 0
uncertain = 0
for m, n in cs:
    for _ in range(1500):

        def pt():
            h = rng.choice([rng.randrange(10**9), 0, 1, 10**11, 10**20])
            x = rng.choice(
                [
                    rng.randrange(-5 * D, 6 * D),
                    0,
                    1,
                    D - 1,
                    D,
                    rng.randrange(-(10**13), 10**13),
                ]
            )
            return x, h

        I = pt()
        J = pt()
        K = pt()
        lo, hi = interval(D, I, J, K, m, n, 4 * m, m - n)
        assert hi >= 0
        if lo < 0:
            assert zero(D, I, J, K, m, n, 4 * m, m - n)
            uncertain += 1
        count += 1
print(
    count,
    "random boundary checks",
    uncertain,
    "symbolically verified zeros with overlapping intervals",
)
for m, n in cs + [(1, 1)]:
    u, v = 4 * m * 999, 1000 * (m - n)
    if m == n:
        u, v = 1000000, 1
    z = 10**9
    z0 = z * z - 1
    w0 = 2 * z
    s = z * z + 1
    D = s * 10**17
    I = (z0, w0)
    M = 10**70
    J = (-(m - n) * z0 * M, (m + n) * w0 * M)
    K = (-J[0], J[1])
    for (x, h), (y, k) in [(I, J), (I, K), (J, K)]:
        assert 0 <= x * k + y * h <= D * (h + k)
    assert J[0] + K[0] == 0 and J[1] == K[1]  # exact A_jk = 0
    lo, hi = interval(D, I, J, K, m, n, u, v)
    assert hi < 0, (m, n, u, v)
    if m > n:
        assert interval(D, I, J, K, m, n, 4 * m, m - n)[0] > 0
    print(
        "failure and switch" if m > n else "equal weights, failure at one million",
        m,
        n,
        "negative normalized F/r upper bound",
        float(Q(hi, P * s * n * v)),
    )
