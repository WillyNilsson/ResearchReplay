"""Exact checks for Section 5.3. Uses only Python's standard library."""

from fractions import Fraction
from itertools import combinations, product


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def check(n, weights, expected_count, expected_scale):
    signs = list(product((1, -1), repeat=n))
    total = sum(weights)
    scale = total
    sites = {
        tuple(Fraction(x, 2) for x in s): tuple(x * w for x, w in zip(s, weights))
        for s in signs
    }
    for k in (1, 2):
        for support in combinations(range(n), k):
            c = total - 2 * sum(weights[j] for j in support)
            assert c >= 0
            scale += c
            if c:
                for s in product((1, -1), repeat=k):
                    x = [0] * n
                    for i, z in zip(support, s):
                        x[i] = z
                    sites[tuple(x)] = tuple(Fraction(c * y, k) for y in x)
    assert len(sites) == expected_count and scale == expected_scale

    for i in range(n):
        assert sum(v[i] for v in sites.values()) == 0
        for j in range(n):
            assert sum(v[i] * x[j] for x, v in sites.items()) == scale * int(i == j)

    for s in signs:
        charges = {x: dot(v, s) for x, v in sites.items()}
        cost = 0
        for x in sites:
            if charges[x] <= 0:
                continue
            distance = 1 if all(2*x[i] == s[i] for i in range(n)) else Fraction(1, 2)
            y = tuple(z - distance*t for z, t in zip(x, s))
            mass = charges[x]
            assert charges[y] == -mass
            assert max(abs(u-v) for u, v in zip(x, y)) == distance
            charges[x] = charges[y] = 0
            cost += distance * mass
        assert cost == scale and not any(charges.values())
    print(n, "dimensions,", len(sites), "points, scale", scale, "and",
          len(signs), "exact transport checks passed.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled")
    check(5, (1, 1, 1, 1, 0), 58, 24)
    check(6, (1,) * 6, 136, 60)
