#!/usr/bin/env python3
"""Exact finite checks for Different critical exponents for Markov type and martingale type.

Run with Python 3, with no external packages.  This is a regression test for
some identities in Sections 2, 3, 5, 7 and 8.  It does not test the limiting steps
or certify the theorem.  All moment recurrences are evaluated over Q.
"""

from fractions import Fraction as Q
from random import Random


def solve(matrix, vector):
    """Gauss-Jordan elimination for the small transient systems below."""
    n = len(vector)
    rows = [[Q(x) for x in a] + [Q(b)] for a, b in zip(matrix, vector)]
    for i in range(n):
        k = next(k for k in range(i, n) if rows[k][i])
        rows[i], rows[k] = rows[k], rows[i]
        rows[i] = [v / rows[i][i] for v in rows[i]]
        for k in range(n):
            if k != i:
                rows[k] = [a - rows[k][i] * b for a, b in zip(rows[k], rows[i])]
    return [r[-1] for r in rows]


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def rates(masses, conductance):
    return [[x / m for x in row] for row, m in zip(conductance, masses)]


def transient(r, k):
    return [[k[i] + sum(row) if i == j else -x
             for j, x in enumerate(row)] for i, row in enumerate(r)]


def moments(r, k, z, terminal):
    """Integrate 1, S_z and S_z^2 from each start against a terminal density.

    First-step equations, with total exit rate sum(r[i]) + k[i].  The
    choice terminal=k gives ordinary paths up to killing.  The entries of
    terminal may also be signed (for the terminal observable).
    """
    s = range(len(k))
    a = transient(r, k)
    w = solve(a, terminal)
    first = solve(a, [sum(r[i][j] * z[i][j] * w[j] for j in s) for i in s])
    second = solve(a, [sum(r[i][j] * (z[i][j]**2 * w[j]
                                      + 2 * z[i][j] * first[j]) for j in s)
                       for i in s])
    return w, first, second


def data(rng, n, mode):
    """Connected conductances and three killing patterns, including zeros."""
    s = range(n)
    pos = lambda: Q(rng.randint(1, 7), rng.randint(1, 5))
    signed = lambda: Q(rng.randint(-6, 6), rng.randint(1, 6))
    c = [[Q(0) for _ in s] for _ in s]
    g = [[Q(0) for _ in s] for _ in s]
    for i in s:
        for j in range(i):
            if i == j + 1 or rng.randrange(2):
                c[i][j] = c[j][i] = pos()
                g[i][j] = signed()
                g[j][i] = -g[i][j]
    m = [pos() for _ in s]
    k = [pos() if mode == 0 or i == 0 or (mode == 1 and i % 2 == 0)
         else Q(0) for i in s]
    return s, m, c, k, g, [signed() for _ in s], [signed() for _ in s]


def walk_checks(d):
    s, m, c, k, g, f, b = d
    r = rates(m, c)
    a = [m[i] * k[i] for i in s]
    h = transient(r, k)
    w, first, second = moments(r, k, g, k)
    assert w == [1] * len(s)
    assert [dot(m, col) for col in zip(*h)] == a
    assert dot(a, first) == 0

    # Mark a jump, and test the difference of the endpoint data.
    v, paired, _ = moments(r, k, g, [k[i] * f[i] for i in s])
    transfer = sum(c[i][j] * g[i][j] * (v[j] - v[i]) for i in s for j in s)
    assert transfer == sum(a[i] * (paired[i] - f[i] * first[i]) for i in s)
    # The dual bound at exponent two is an equality on scalar data.
    energy = sum(c[i][j] * (v[i] - v[j])**2 for i in s for j in s)
    error = sum(a[i] * (v[i] - f[i])**2 for i in s)
    assert energy + 2 * error == 2 * sum(a[i] * f[i] * (f[i] - v[i]) for i in s)

    # Quadratic odd labels with boundary terms, including the exact deficit.
    z = [[g[i][j] + b[i] - b[j] for j in s] for i in s]
    _, _, total = moments(r, k, z, k)
    budget = (sum(c[i][j] * g[i][j]**2 for i in s for j in s)
              + 2 * sum(a[i] * b[i]**2 for i in s))
    t = [dot(r[i], g[i]) - k[i] * b[i] for i in s]
    loss = 2 * dot([m[i] * t[i] for i in s], solve(h, t))
    assert budget - dot(a, total) == loss >= 0
    assert dot(a, second) <= sum(c[i][j] * g[i][j]**2 for i in s for j in s)


def pinning(d, scale):
    s, m, c, k, g, _, _ = d
    r = rates(m, c)
    extra = [x + 1 / scale for x in k]
    h = transient(r, extra)
    u = solve(h, k)
    # Observe on odd and even states separately. Some terminal rates vanish.
    vs = []
    for mode in range(2):
        f = [u[i] if i % 2 == mode else Q(0) for i in s]
        v = solve(h, f)
        vs.append(v)
        direct = moments(r, extra, g, f)
        mp = [m[i] * v[i]**2 for i in s]
        cp = [[c[i][j] * v[i] * v[j] for j in s] for i in s]
        rp = rates(mp, cp)
        kp = [f[i] / v[i] for i in s]
        transformed = moments(rp, kp, g, kp)
        assert all(sum(rp[i]) + kp[i] == sum(r[i]) + extra[i] for i in s)
        for x, y in zip(direct, transformed):
            assert all(x[i] == v[i] * y[i] for i in s)
            assert sum(m[i] * f[i] * x[i] for i in s) == sum(
                mp[i] * kp[i] * y[i] for i in s)
        # Equality of path weights for one real segment, also if it has no jumps.
        for start in s:
            for end in s:
                path = list(range(start, end + 1)) if start <= end else list(
                    range(start, end - 1, -1))
                x = m[start] * f[start] * f[end]
                y = mp[start] * kp[start] * kp[end]
                for i, j in zip(path, path[1:]):
                    x *= r[i][j]
                    y *= rp[i][j]
                assert x == y
    assert [sum(z) for z in zip(*vs)] == solve(h, u)


def discrete(d, n):
    s, m, c, _, g, _, _ = d
    r = rates(m, c)
    tick = max(map(sum, r)) + 1
    p = [[r[i][j] / tick if i != j else 1 - sum(r[i]) / tick for j in s]
         for i in s]
    one = [sum(p[i][j] * g[i][j]**2 for j in s) for i in s]
    b = [dot(p[i], g[i]) for i in s]
    x = y = [Q(0) for _ in s]
    for _ in range(n):
        y = [sum(p[i][j] * (y[j] + 2 * g[i][j] * x[j] + g[i][j]**2)
                 for j in s) for i in s]
        x = [b[i] + dot(p[i], x) for i in s]
    loss, v = Q(0), b
    for lag in range(1, n):
        loss += 2 * (n - lag) * sum(m[i] * b[i] * v[i] for i in s)
        v = [dot(p[i], v) for i in s]
    assert n * dot(m, one) - dot(m, y) == loss >= 0


def new_walk(d, h, tau, z):
    """General transform, including h supported where old killing vanishes."""
    s, m, c, k, g, _, _ = d
    r = rates(m, c)
    exit_ = [sum(r[i]) + k[i] + tau[i] for i in s]
    v = solve([[exit_[i] if i == j else -r[i][j] * z[i][j] for j in s]
               for i in s], h)
    assert min(v) > 0
    mp = [m[i] * v[i]**2 for i in s]
    cp = [[c[i][j] * z[i][j] * v[i] * v[j] for j in s] for i in s]
    rp = rates(mp, cp)
    kp = [h[i] / v[i] for i in s]
    assert all(sum(rp[i]) + kp[i] == exit_[i] for i in s)
    weight = sum(mp[i] * kp[i] for i in s)
    defect = sum(c[i][j] * (1 - z[i][j]) * v[i] * v[j] for i in s for j in s)
    assert weight == (sum(m[i] * (k[i] + tau[i]) * v[i]**2 for i in s)
                      + sum(c[i][j] * (v[i] - v[j])**2 for i in s for j in s) / 2
                      + defect)
    return mp, cp, rp, kp, weight


def cuts(d):
    """Check survival weighting, middle-list masses and cut cost pairs."""
    s, m, c, k, g, _, _ = d
    r = rates(m, c)
    zeros = [Q(0) for i in s]
    ones = [[Q(1) for j in s] for i in s]
    h = [Q(int(x == 0)) for x in k] if min(k) == 0 else [Q(i + 1) for i in s]
    # Rational weights test the identity independently of an exponential model.
    z = [[1 / (1 + g[i][j]**2) for j in s] for i in s]
    mp, cp, rp, kp, weight = new_walk(d, h, zeros, z)
    assert sum(cp[i][j] * g[i][j]**2 for i in s for j in s) <= weight
    for start in s:
        for end in s:
            path = list(range(start, end + 1)) if start <= end else list(
                range(start, end - 1, -1))
            x = m[start] * h[start] * h[end] / (sum(r[end]) + k[end])
            y = mp[start] * kp[start] * kp[end] / (sum(rp[end]) + kp[end])
            for i, j in zip(path, path[1:]):
                x *= r[i][j] * z[i][j] / (sum(r[i]) + k[i])
                y *= rp[i][j] / (sum(rp[i]) + kp[i])
            assert x == y

    # Compare expected sum of squared in-piece costs with an ordered-pair
    # expansion in the uncut walk. A marked jump starts the remaining clock.
    costs = [[g[i][j]**2 for j in s] for i in s]
    activity = [dot(r[i], costs[i]) for i in s]
    mp, cp, rp, kp, _ = new_walk(d, k, [x / 3 for x in activity], ones)
    kc = [kp[i] + 4 * activity[i] for i in s]
    _, first, second = moments(rp, kc, costs, kc)
    from_pieces = sum(mp[i] * kc[i] * second[i] for i in s)
    from_pairs = sum(cp[i][j] * (costs[i][j]**2 + 2 * costs[i][j] * first[j])
                     for i in s for j in s)
    assert from_pieces == from_pairs


def tree_check(rng, d, m):
    """All branches of a depth d binary tree, split into m bins.  Here p=2."""
    from itertools import product
    target = list(product((-1, 1), repeat=d))
    x = {s[:i]: Q(rng.randrange(-3, 4)) for i in range(d) for s in target}
    length = d // m
    assert length * m == d

    def fill(array):
        mass, chosen, y = {}, {}, {}
        for j in reversed(range(m)):
            for u in product((-1, 1), repeat=j * length):
                children = [u + w for w in product((-1, 1), repeat=length)]
                best = max(children, key=lambda v: mass.get(v, 0))
                chosen[u] = best
                rays = [[v[t] * array[v[:t]] for t in range(len(u), len(v))]
                        for v in children]
                energy = max((sum(ray[a:b])**2 / length)
                             for ray in rays for a in range(length)
                             for b in range(a + 1, length + 1))
                mass[u] = energy + sum(mass.get(v, 0) for v in children)
                for v in children:
                    if v != best:
                        assert 2 * mass.get(v, 0) <= mass[u]
                mean = sum(best[t] * array[best[:t]]
                           for t in range(len(u), len(best))) / length
                for t in range(len(u), len(best)):
                    y[best[:t]] = mean * best[t]
        assert sum(z**2 for z in y.values()) <= mass[()]
        residual = {u: array[u] - y.get(u, 0) for u in array}
        for s in target:
            values = [s[t] * residual[s[:t]] for t in range(d)]
            for j in range(0, d, length):
                if chosen[s[:j]] == s[:j + length]:
                    assert sum(values[j:j + length]) == 0
            prefixes = [Q(0)]
            for value in values:
                prefixes.append(prefixes[-1] + value)
            # All consecutive intervals at once, with a loose absolute constant.
            assert (max(prefixes) - min(prefixes))**2 <= 144 * length * mass[()]
        return y

    left = fill(x)
    right = fill({u: -v for u, v in x.items()})
    assert left == {u: -v for u, v in right.items()}



def main():
    if not __debug__:
        raise SystemExit("Run without -O to enable exact checks.")
    rng = Random(231940)
    models = [data(rng, n, k) for n in range(2, 8) for k in range(3)
              for _ in range(2)]
    for model in models:
        walk_checks(model)
        cuts(model)
        for j in (-3, 0, 3):
            pinning(model, Q(2)**j)
        for n in (1, 2, 3, 6, 9):
            discrete(model, n)
    for d, m in ((2, 1), (2, 2), (4, 4), (6, 3), (8, 2), (8, 4), (8, 8)):
        tree_check(rng, d, m)
    print(f"Passed exact rational identities on {len(models)} reversible networks.")
    print("Five discrete lengths, three dyadic scales, two time-observation sets.")
    print("Verified transformed weights, cut costs, and seven binary tree fillings.")
    print("These finite checks do not certify the theorem.")


if __name__ == "__main__":
    main()
