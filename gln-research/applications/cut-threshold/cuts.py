#!/usr/bin/env python3
"""A five-site test using Theorem 1 and independent finite checks.
Supply is an iterable of sorted pairs. Demand is a dict of nonnegative
rational weights on sorted pairs. For bit counts use integers.
"""

from itertools import combinations, permutations, product
from fractions import Fraction as Q
from math import isqrt

V = tuple(range(5))
PAIRS = tuple(combinations(V, 2))


def pair(i, j):
    return min(i, j), max(i, j)


def marked(supply, demand):
    """Return each marked partition and the comparison data in Theorem 1."""
    edges = set(supply)
    if not edges.issubset(PAIRS) or not set(demand).issubset(PAIRS):
        raise ValueError("use sorted pairs of distinct integers from 0 to 4")
    if any(w < 0 or not isinstance(w, (int, Q)) for w in demand.values()):
        raise ValueError("use nonnegative integers or fractions")
    out = []
    for hub in PAIRS:
        tips = [v for v in V if v not in hub]
        if any(pair(i, j) not in edges for i in hub for j in tips):
            continue
        tri = tuple(combinations(tips, 2))
        t = min(demand.get(e, 0) for e in (hub, *tri))
        if not t:
            continue
        lam = t if hub in edges else demand[hub]
        p, q, r = sorted(t if e in edges else demand[e] for e in tri)
        if lam * (q - p) < 4 * p * q:
            out.append((hub, lam, p, q, r))
    return out


def cut(S):
    return {e: int((e[0] in S) != (e[1] in S)) for e in PAIRS}


def dot(L, d):
    return sum(L[e] * d[e] for e in PAIRS)


def reduce_test():
    cuts = [cut(T) for n in (1, 2) for T in combinations(V, n)]
    count = 0
    for a, b in PAIRS:
        tips = [v for v in V if v not in (a, b)]
        cross = {pair(u, v) for u in (a, b) for v in tips}
        m = {e: 1 if e in cross else 2 for e in PAIRS}
        # Test all possible coefficient vectors using their linear basis.
        for f, g in product(PAIRS, repeat=2):
            L = {e: int(e == f) for e in PAIRS}
            d = {e: int(e == g) for e in PAIRS}
            P = sum(d[e] if e in cross else -d[e] for e in PAIRS)
            value = -dot(L, m) * P
            for i in tips:
                j, k = [v for v in tips if v != i]
                E = d[pair(a, i)] + d[pair(b, i)] - d[a, b]
                A = d[pair(a, j)] + d[pair(a, k)] - d[j, k]
                B = d[pair(b, j)] + d[pair(b, k)] - d[j, k]
                value += (
                    dot(L, cut([i])) * E
                    + dot(L, cut([a, i])) * A
                    + dot(L, cut([b, i])) * B
                )
            assert value == 2 * dot(L, d)
            count += 1
        assert all(sum(d[e] if e in cross else -d[e] for e in PAIRS) >= 0 for d in cuts)
    return count


def circular(d):
    # Recover and resynthesize a circular sum of cuts without using its embedding.
    for order in permutations(V[1:]):
        order = (0, *order)
        if order[1] > order[-1]:
            continue

        def D(i, j):
            return 0 if i % 5 == j % 5 else d[pair(order[i % 5], order[j % 5])]

        w = {
            (i, j): D(i, j) + D(i + 1, j + 1) - D(i, j + 1) - D(i + 1, j)
            for i, j in PAIRS
        }
        if min(w.values()) < 0:
            continue
        cuts = [(v, cut(order[i + 1 : j + 1])) for (i, j), v in w.items()]
        assert all(sum(v * x[e] for v, x in cuts) == 2 * d[e] for e in PAIRS)
        return True
    return False


def graph_tests():
    minor, checked, disconnected = 0, 0, 0
    for flags in product((False, True), repeat=10):
        edges = {e for e, f in zip(PAIRS, flags) if f}
        # On five vertices any K_23 minor already occurs as a subgraph.
        if any(
            all(pair(u, v) in edges for u in hub for v in V if v not in hub)
            for hub in PAIRS
        ):
            minor += 1
            continue
        for mode in range(3):
            d = [[0 if i == j else 10**5 for i in V] for j in V]
            for i, j in edges:
                d[i][j] = d[j][i] = (
                    1 if mode == 0 else ((3 * i + 7 * j + mode) ** 2 + 5 * i * j) % 11
                )
            for k, i, j in product(V, repeat=3):
                d[i][j] = min(d[i][j], d[i][k] + d[k][j])
            if max(max(row) for row in d) >= 10**5:
                disconnected += 1
                break
            assert circular({e: d[e[0]][e[1]] for e in PAIRS})
            checked += 1
    assert minor + checked // 3 + disconnected == 1024
    return minor, checked, disconnected


def interval_root(q):
    scale = 2**128
    k = isqrt(q.numerator * scale**2 // q.denominator)
    return Q(k, scale), Q(k + 1, scale)


def example():
    hub = (0, 1)
    cross = {(a, i) for a in hub for i in (2, 3, 4)}
    tri = {(2, 3): 2, (2, 4): 1, (3, 4): 7}

    def demand(lam):
        return {hub: lam, **tri}

    assert marked(cross, demand(7)) == [(hub, 7, 1, 2, 7)]
    assert marked(cross, demand(8)) == []
    # Direct spoke budgets obtained by sending the hub excess through 2
    # and routing both excess triangle demands through 0.
    z = Q(1023, 1025)
    w = Q(64, 1025)
    u = -Q(1015, 1033)
    v = Q(192, 1033)
    assert z * z + w * w == u * u + v * v == 1
    H = 2**32
    I, J, K = (z / 128, w / 128), (H * u, H * v), (-H * u, H * v)
    # Coordinates are on three distinct pages, with 0 and 1 on the spine.
    pts = [(Q(0), Q(0)), (Q(1), Q(0)), I, J, K]
    dist = {
        (i, j): interval_root(
            (pts[i][0] - pts[j][0]) ** 2 + (pts[i][1] + pts[j][1]) ** 2
        )
        for i, j in PAIRS
    }
    for l in (7, 8):
        y = {(0, 2): l + 1, (1, 2): l, (0, 3): 8, (1, 3): 1, (0, 4): 7, (1, 4): 1}
        L = {e: y.get(e, 0) - demand(l).get(e, 0) for e in PAIRS}
        assert all(dot(L, cut(T)) >= 0 for n in (1, 2) for T in combinations(V, n))
        lo, hi = [
            sum(L[e] * dist[e][side ^ (L[e] < 0)] for e in PAIRS) for side in (0, 1)
        ]
        assert hi - lo < Q(1, 10**33)
        assert hi < -Q(1, 100000) if l == 7 else lo > 0
        print("Hub demand", l, "book slack (display rounded)", f"{float(lo):.12g}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions for this check.")
    print("Bilinear decomposition tests", reduce_test())
    print(
        "K23-containing graphs, distance tables checked, disconnected graphs",
        graph_tests(),
    )
    example()
