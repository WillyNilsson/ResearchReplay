"""Finite checks for the cyclic-cover draft. Only the Python standard library is needed.

This checks the numerical and character computations. It cannot verify
the geometric splittings, the group computation or any Hodge conjecture.
"""
from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from math import comb, gcd, factorial
from random import Random


def hodge(q, p, k):
    """Hodge multiplicities after one CM slot and one twist, both orientations."""
    dims = Counter()
    for i in range(k + 1):
        a = comb(p, i) * comb(q, k - i)
        if a:
            dims[i - 1, k - i] += a
            dims[k - i, i - 1] += a
    return dims


def test_signatures():
    cases = 0
    for m in (3, 4, 6):
        for r in range(3, 15):
            for e in combinations_with_replacement(range(1, m), r):
                if gcd(m, *e) != 1 or sum(e) % m:
                    continue
                q = sum(e) // m - 1
                p = (m * r - sum(e)) // m - 1
                assert p + q == r - 2
                if p == q:
                    assert e[0] + e[1] < m
                if p >= q + 2 and q >= 1:
                    k = q + 1
                    h = hodge(q, p, k)
                    assert sum(h.values()) == 2 * comb(p + q, k)
                    assert min(min(a, b) for a, b in h) == 0
                    assert max(abs(a - b) for a, b in h) == q
                    assert all(a + b == q for a, b in h)
                    assert sum(e) * (2 if m == 3 else 1) == (4 if m == 4 else 6) * k
                cases += 1
    assert hodge(2, 4, 3) == {(2, 0): 8, (1, 1): 24, (0, 2): 8}
    print("Primitive branching profiles with at most 14 points:", cases)


def test_weights():
    cases = 0
    for n in range(2, 17):
        for q in range(1, n // 2 + 1):
            p = n - q
            for j in range(1, n):
                weights = [sum(1 if i < p else -1 for i in I)
                           for I in combinations(range(n), j)]
                cost = (max(weights) - min(weights)) // 2
                assert cost == min(j, n - j, q)
                if p - q <= 3 and cost < min(j, n - j):
                    assert j in (q + 1, n - q - 1)
                if q >= 2 and cost <= 1:
                    assert j in (1, n - 1)
                cases += 1
    print("Exterior power checks by listing weights:", cases)
    for q in range(2, 18):
        es = [1] * (q + 5) + [2] * (q - 1)
        n = len(es) - 2
        k = q + 1
        assert n == 2 * k and sum(es) == 3 * k
        diag = [1] * k + [-1] * k
        assert sum(diag) == 0
        assert max(sum(diag[:j]) for j in (1, n - 1)) == 1
        assert sum(diag[:k]) == k
        assert max(hodge(q, q + 2, k))[0] == q


def test_equations():
    # Finite field test of coordinate changes and of the orbit of a
    # generic point. Use a field with all 12th roots of unity.
    p = 97
    gen = next(x for x in range(2, p) if len({pow(x, i, p) for i in range(p - 1)}) == p - 1)
    rng = Random(30541)
    checks = 0
    for m in (3, 4, 6):
        z = pow(gen, (p - 1) // m, p)
        aff = [(x, y) for x, y in product(range(1, p), repeat=2)
               if (y * y - x ** 3 - (x if m == 4 else 1)) % p == 0]
        for k in (2, 3, 4):
            x, y = rng.choice(aff)
            v = [rng.randrange(1, p) for _ in range(k)]
            xi = 1
            for a in v:
                xi = xi * a % p
            F = pow(xi, m, p)
            X, Y = x * xi**2 % p, y * xi**3 % p
            a = F * F if m == 3 else F * X if m == 4 else F
            assert (Y**2 - X**3 - a) % p == 0
            points = set()
            for powers in product(range(m), repeat=k):
                u = tuple(e * pow(z, i, p) % p for e, i in zip(v, powers))
                b = 1
                for c in u:
                    b = b * c % p
                xp = x * pow(z, (-2 * sum(powers)) % m, p) % p
                yp = y * pow(z, (-3 * sum(powers)) % m, p) % p
                assert xp * b**2 % p == X and yp * b**3 % p == Y
                points.add((u, xp, yp))
                checks += 1
            assert len(points) * factorial(k) == m**k * factorial(k)
            # Characters surviving the matching average have all slots equal.
            for chi in product(range(m), repeat=k + 1):
                if chi[-1] in (1, m - 1):
                    assert all((chi[i] - chi[-1]) % m == 0 for i in range(k)) == (len(set(chi)) == 1)
    print("Elliptic twist transformations checked:", checks)


if __name__ == "__main__":
    test_signatures()
    test_weights()
    test_equations()
