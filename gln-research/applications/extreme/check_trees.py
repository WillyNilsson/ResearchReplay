#!/usr/bin/env python3
"""Small exact checks for the tree argument. Python standard library only."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb

from check_extreme import rank


def adjacency(code):
    vertices = range(len(code) + 2)
    adj = [set() for _ in vertices]
    degree = [1 + code.count(i) for i in vertices]
    for v in code:
        u = degree.index(1)
        adj[u].add(v)
        adj[v].add(u)
        degree[u] -= 1
        degree[v] -= 1
    a, b = [v for v in vertices if degree[v] == 1]
    adj[a].add(b)
    adj[b].add(a)
    return adj


def distances(adj):
    table = []
    for start in range(len(adj)):
        d = {start: 0}
        queue = [start]
        for x in queue:
            for y in adj[x]:
                if y not in d:
                    queue.append(y)
                    d[y] = d[x] + 1 + (x+y) % 3
        table.append(d)
    return table


def classes(d, nodes):
    # Every collinear triple forces three entries to have the same
    # scale in any decomposition. Count connected classes of entries.
    pairs = list(combinations(sorted(nodes), 2))
    names = {p: p for p in pairs}

    def rep(p):
        while p != names[p]:
            p = names[p]
        return p

    for a, b, c in combinations(sorted(nodes), 3):
        lengths = sorted((d[a][b], d[a][c], d[b][c]))
        if lengths[0]+lengths[1] == lengths[2]:
            names[rep((a, b))] = rep((b, c))
            names[rep((a, c))] = rep((b, c))
    return len({rep(p) for p in pairs})


def dimension(d, leaves, internal):
    # Count pairs using the marked vertices on a path.
    if not internal:
        return comb(len(leaves), 2)
    return 1 + sum(all(d[a][b] != d[a][p]+d[p][b] for p in internal)
                   for a, b in combinations(leaves, 2))


def signature(d, leaves):
    # kappa = log 4. With at most five leaves and integral edges,
    # exp(2*kappa*ell) >= 16 > n+1. Use 2*cosh(kappa*d) exactly.
    c = [[4**d[a][b] + Q(1, 4**d[a][b]) for a in leaves] for b in leaves]
    for i in range(len(c)):
        p = c[i][i]
        assert p > 0 if i == 0 else p < 0
        for j in range(i+1, len(c)):
            for k in range(i+1, len(c)):
                c[j][k] -= c[i][k]*c[j][i]/p


def small_trees():
    trees = assignments = extreme = tests = 0
    for n in range(2, 7):
        for code in product(range(n), repeat=n-2):
            adj = adjacency(code)
            leaves = [i for i in range(n) if len(adj[i]) == 1]
            rest = [i for i in range(n) if len(adj[i]) > 1]
            d = distances(adj)
            trees += 1
            if len(leaves) >= 3:
                signature(d, leaves)
                tests += 1
            for k in range(len(rest)+1):
                for internal in combinations(rest, k):
                    expected = dimension(d, leaves, internal)
                    assert classes(d, leaves + list(internal)) == expected
                    assignments += 1
                    extreme += expected == 1
    assert trees == sum(n**(n-2) for n in range(2, 7))
    print("Labeled trees on 2 to 6 vertices:", trees)
    print("Markings with all leaves marked:", assignments)
    print("One class of distance entries:", extreme)
    print("Hyperbolic Gram signatures:", tests)


def tripod():
    # Coordinates are four locations relative to x on the third arm.
    # This is the interlacing case with distinct weights on the two pairs.
    checks = 0
    for m in range(3, 10):
        for i, j in combinations(range(1, m), 2):
            a, b = Q(i, m), Q(j, m)
            alpha = (a, 1-a)
            beta = (b, 1-b)
            for r, s, t in [(1, 2, 3), (2, 5, 1)]:
                h = [s/a, s/b, t/(1-a), t/(1-b), r]
                arm = [0, 0, 1, 1, 2]
                d = [[abs(x-y) if arm[k] == arm[l] else x+y
                      for k, x in enumerate(h)] for l, y in enumerate(h)]
                assert classes(d, range(5)) == 1
                A = [[(d[i][4]**2+d[j][4]**2-d[i][j]**2)/2
                      for i in range(4)] for j in range(4)]
                assert rank(A) == 3
                kernel = [alpha[0], -beta[0], alpha[1], -beta[1]]
                assert all(sum(x*y for x, y in zip(row, kernel)) == 0 for row in A)
                X = [(r, -h[0], 0), (r, -h[1], 0), (r, 0, -h[2]), (r, 0, -h[3])]
                assert all(A[i][j] == 2*sum(x*y for x, y in zip(v, w))-sum(v)*sum(w)
                           for i, v in enumerate(X) for j, w in enumerate(X))
                checks += 1
    assert (Q(1, 4)*0 + Q(3, 4)*2) == (Q(3, 4)*1 + Q(1, 4)*3)
    print("Unmarked tripods and four-coordinate kernel relations:", checks)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use Python without -O so assertions are active.")
    small_trees()
    tripod()
