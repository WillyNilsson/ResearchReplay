"""Integer sanity checks for Two twists. No geometry or Hodge conjecture is
proved by this script. Uses Python 3 and only the standard library.
"""
from collections import Counter
from itertools import combinations
from math import comb, gcd
from random import Random


def hodge(q):
    p, k = q + 4, q + 2
    h = Counter()
    for i in range(k + 1):
        a = comb(p, i) * comb(q, k - i)
        if a:
            h[i - 2, k - i] += a
            h[k - i, i - 2] += a
    assert min(min(a, b) for a, b in h) == 0
    assert sum(h.values()) == 2 * comb(p + q, k)
    for r in range(k + 1):
        if (2 * r - k - k) % (2 * k) == 0:
            assert r in (0, k)
            assert abs((2 * r - k) * (p - q)) == 4 * k
    return h


def rank(A, p):
    A = [[x % p for x in row] for row in A]
    r = 0
    for j in range(len(A[0])):
        for i in range(r, len(A)):
            if A[i][j]:
                break
        else:
            continue
        A[i], A[r] = A[r], A[i]
        t = pow(A[r][j], -1, p)
        for i in range(r + 1, len(A)):
            c = t * A[i][j] % p
            A[i] = [(x - c * y) % p for x, y in zip(A[i], A[r])]
        r += 1
    return r


def ratio_tests():
    p = 65537
    rng = Random(260106)
    count = 0
    for q in range(1, 15):
        k, r = q + 2, 2 * q + 6
        pts = rng.sample(range(1, p), r)
        forms = [[pow(x, i, p) for i in range(k + 1)] for x in pts]
        for s in ([0] * q, [rng.randrange(1, p) for _ in range(q)]):
            ratios = [[a - x * b for a, b in zip(forms[2 * i], forms[2 * i + 1])]
                      for i, x in enumerate(s)]
            for extra in combinations(forms[-6:], 3):
                assert rank(ratios + list(extra), p) == k + 1
                count += 1
        weights = []
        for x in pts:
            v = 1
            for y in pts:
                if y != x:
                    v = v * (x - y) % p
            weights.append(pow(v, -1, p))
        for t in range(r - 1):
            assert sum(a * pow(x, t, p) for x, a in zip(pts, weights)) % p == 0
    print("Plane restrictions checked over the finite field:", count)


def towers():
    count = 0
    for m in range(4, 181, 2):
        for six in (False, True):
            if six and m % 6:
                continue
            d = m // 2
            res = [m // 6] * 6 if six else [1, 1, d - 1, d - 1]
            pairs = [1, m - 1, 2, m - 2, d, d]
            for j in range(1, m):
                ls = [a * j % m for a in pairs + res]
                zeros = ls.count(0)
                assert sum(ls) % m == 0
                q = sum(ls) // m - 1
                p = len(ls) - zeros - 2 - q
                delta = abs(p - q)
                if six:
                    assert delta == (0, 4, 2, 0, 2, 4)[j % 6]
                    assert len(set(ls[-6:])) == 1
                else:
                    assert delta == (2 if j % 2 and j != d else 0)
                if min(p, q) > 0:
                    lo, n = min(p, q), p + q
                    missing = {min(b, n - b) - lo for b in range(1, n)
                               if min(b, n - b) > lo}
                    assert missing == set(range(1, delta // 2 + 1))
                if gcd(j, m) == 1:
                    assert delta == (4 if six else 2)
                count += 1
    print("Characters tested in the two sample towers:", count)


def cones():
    # M has diagonal -(m-1) and off-diagonal 1.
    # Check that every sum-zero vector e_i-e_0 has eigenvalue -m.
    for m in range(2, 130):
        M = [[1 - m * (a == b) for a in range(m)] for b in range(m)]
        assert all(sum(row) == 0 for row in M)
        for i in range(1, m):
            for j, row in enumerate(M):
                assert row[i] - row[0] == -m * ((i == j) - (j == 0))
    print("Cone intersection matrices tested:", 128)


if __name__ == "__main__":
    assert hodge(2) == {(2, 0): 30, (1, 1): 80, (0, 2): 30}
    for q in range(1, 101):
        hodge(q)
    print("Corrected middle Hodge profiles tested:", 100)
    ratio_tests()
    towers()
    cones()
