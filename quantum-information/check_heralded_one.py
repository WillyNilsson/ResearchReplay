#!/usr/bin/env python3
"""Exact finite checks of the separable core construction in order.tex."""
if not __debug__:
    raise SystemExit("Run with assertions enabled.")

from collections import defaultdict, Counter


def character_averages(h, root_m):
    """Return the unnormalized phase average, computed solely from exponents."""
    pairs = [(j, k) for j in range(h) for k in range(h) if j != k]
    dim = h * h
    unit = lambda i: tuple(int(i == k) for k in range(dim))
    x = [(unit(i), 1 if i < h else root_m) for i in range(dim)]
    y = [(tuple(-z for z in unit(k)), 1) for k in range(h)]
    for e, (j, k) in enumerate(pairs, start=h):
        y.append(
            (tuple(u - v - w for u, v, w in zip(unit(j), unit(k), unit(e))), root_m)
        )
    group = defaultdict(list)
    for i, (a, r) in enumerate(x):
        for j, (b, s) in enumerate(y):
            c = tuple(u + v for u, v in zip(a, b))
            group[c].append(((i, j), r * s))
    gram = Counter()
    for vec in group.values():
        for i, v in vec:
            for j, w in vec:
                gram[i, j] += v * w
    return gram


def separate(h, root_m):
    """Independently construct the separable decomposition of Z sigma."""
    pairs = [(j, k) for j in range(h) for k in range(h) if j != k]
    m = root_m**2
    dim = h**2
    gram = Counter()
    residual = {(i, j) for i in range(dim) for j in range(dim) if i >= h or j >= h}
    for r, (j, k) in enumerate(pairs, start=h):
        # Exact product-vector average over fourth roots of unity.
        for omega in (1, -1, 1j, -1j):
            alice = {j: 1, r: root_m * omega}
            bob = {k: 1, r: root_m * omega.conjugate()}
            v = {(a, b): av * bv for a, av in alice.items() for b, bv in bob.items()}
            for a, va in v.items():
                for b, vb in v.items():
                    gram[a, b] += va * vb.conjugate() / 4
        residual.difference_update(((r, r), (j, r), (r, k)))
    for i, j in residual:
        gram[(i, j), (i, j)] += m ** (int(i >= h) + int(j >= h))
    return gram


def check(h, root_m):
    pairs = [(j, k) for j in range(h) for k in range(h) if j != k]
    m = root_m**2
    z = (h + len(pairs) * m) ** 2
    exact = character_averages(h, root_m)
    assert sum(a for (r, c), a in exact.items() if r == c) == z
    sep = separate(h, root_m)
    for j in range(h):
        for k in range(h):
            sep[(j, j), (k, k)] += 1
    assert all(exact[key] == sep[key] for key in exact.keys() | sep.keys())
    # Rows of every non-diagonal core element are supported on its own
    # pair and the corresponding auxiliary element in ratio 1:M.
    for e, (j, k) in enumerate(pairs, start=h):
        row = {c: a for (r, c), a in exact.items() if r == (j, k)}
        assert row == {(j, k): 1, (e, e): m}
        row = {c: a for (r, c), a in exact.items() if r == (e, e)}
        assert row == {(j, k): m, (e, e): m * m}


if __name__ == "__main__":
    for h in range(2, 7):
        for root_m in (1, 2, 7, 30):
            check(h, root_m)
    print("20 exact checks passed for h = 2..6 and M in {1,4,49,900}.")
