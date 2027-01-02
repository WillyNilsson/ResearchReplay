#!/usr/bin/env python3
"""Finite checks for the prescribed multiquadratic kernel draft.

The first routine is the finite dyadic table used for the pure-line theorem.
The other routines check small cases and arithmetic in the examples.
Standard library only. Global existence relies on the written proofs.
"""
from collections import Counter, defaultdict
from functools import reduce
from itertools import combinations, product
from math import isqrt, prod
from operator import xor


def sc(x):
    """Bit coordinates of x in Q2*/Q2*^2, ordered -1, 5, 2."""
    assert x
    v = (x & -x).bit_length()-1
    return ((v % 2) << 2) | {1: 0, 7: 1, 5: 2, 3: 3}[(x >> v) % 8]


def rep(i):
    return [1, -1, 5, -5][i & 3] << (i >> 2)


def join(u, v):
    return u | (v << 3)


def add(s, x):
    if x not in s:
        s.update(y ^ x for y in list(s))


def local(a, b):
    s = {0}
    add(s, join(sc(-a), sc(a*b)))
    add(s, join(sc(a*(a-b)), sc(a)))
    # x = t/4. The three factors have common denominator a square.
    # B bounds valuations of all root differences. Near roots use torsion.
    bound = max((u & -u).bit_length()-1 for u in (a, b, b-a))
    for t in range(1, 1 << (bound+7)):
        if len(s) == 8:
            break
        if t in (4*a, 4*b):
            continue
        u, v, w = sc(t), sc(t-4*a), sc(t-4*b)
        if not (u ^ v ^ w):
            add(s, join(v, u))
    assert len(s) == 8
    return frozenset(s)


def dyadic():
    planes = sorted({tuple(sorted([0, x, y, x ^ y])) for x in range(1, 8)
                     for y in range(x+1, 8)})
    spaces = [(0,)] + [(0, i) for i in range(1, 8)] + planes + [tuple(range(8))]
    assert len(planes) == 7 and all(sc(rep(i)) == i for i in range(8))
    bits = defaultdict(set)
    possible = defaultdict(set)
    masks = Counter()
    for n, r in product(range(1, 7), (1, 3, 5, 7)):
        alpha = r << n
        tabs = [local(-rep(t)*alpha, -rep(t)) for t in range(8)]
        for t, s in enumerate(tabs):
            p = [(3-(len(s & tabs[t ^ w]).bit_length()-1)) % 2 for w in range(8)]
            mask = sum((p[i] ^ p[j] ^ p[i ^ j]) << l for l, (i, j)
                       in enumerate(combinations((1, 2, 4), 2)))
            cubic = sum(p) % 2
            if not cubic:
                masks[mask] += 1
            for z in spaces:
                for m in (1, 2, 3):
                    if all(join(x if m & 1 else 0, x if m & 2 else 0) in s for x in z):
                        if len(z) == 4:
                            bits[z].add(sum(p[x] for x in z) % 2)
                        if not cubic:
                            possible[z].add(mask)
    assert masks == {0: 32, 4: 16, 6: 16}
    assert all(bits[z] == {0, 1} for z in planes)
    for z in spaces:
        expected = {0} if len(z) <= 4 else set()
        if (len(z) <= 2 and z != (0, 3)) or z == (0, 2, 4, 6):
            expected.add(4)
        if (len(z) <= 2 and z != (0, 1)) or z == (0, 2, 5, 7):
            expected.add(6)
        assert possible[z] == expected, (z, possible[z], expected)
    print("Dyadic models: 192, plane tests: 7, subspaces: 16")
    print("Cubic-free masks and counts:", sorted(masks.items()))


def prime(n):
    return n >= 2 and all(n % t for t in range(2, isqrt(n)+1))


def nonsquare(x, p):
    assert x % p
    return int(pow(x, (p-1)//2, p) == p-1)


def residue_tables():
    count = 0
    for p in range(3, 400, 2):
        if not prime(p):
            continue
        pairs = Counter((nonsquare(x, p), nonsquare(x-1, p)) for x in range(2, p))
        for i, j in product(range(2), repeat=2):
            s, t = (-1)**i, (-1)**j
            assert 4*pairs[i, j] == p-2-s-(-1)**((p-1)//2)*t-s*t
            assert (pairs[i, j] == 0) == ((p == 5 and not (i or j)) or
                                           (p == 3 and (i, j) != (1, 0)))
            count += 1
    print("Odd residue sign counts through prime 397:", count)


def artin_table():
    lines = [{0, 1}, {0, 2}, {0, 3}]
    for e in (0, 1):
        for label, expected in zip(lines + [set(range(4))],
                                   [(0, 0, None), (e, None, 0), (None, e, e), (0, 0, 0)]):
            for i, j, l in product(range(2), repeat=3):
                columns = ((i ^ e) | ((i ^ j) << 1), (i ^ l ^ e) | (i << 1))
                valid = all((c & 1)*(x >> 1) == (c >> 1)*(x & 1)
                            for c in columns for x in label)
                table = (not e or len(label) < 4) and all(
                    y is None or x == y for x, y in zip((i, j, l), expected))
                assert valid == table
    print("Cyclic Artin table: all 64 nonzero-space rows and bit choices checked")


def span(generators):
    s = {0}
    for v in generators:
        add(s, v)
    return s


def degree_eight():
    places = {1: 7, 2: 31, 4: 167, 3: 23, 6: 103, 7: 263, 5: 71}
    assert all(prime(p) and p % 8 == 7 for p in places.values())
    fields = [prod(p for g, p in places.items() if g & i) for i in [1, 2, 4]]
    assert fields == [3006353, 19314457, 321194273]
    assert all(d % 8 == 1 for d in fields)
    printed = {1: [2, 4, 6], 2: [4, 3, 7], 4: [3, 6, 5], 3: [1, 6, 7],
               6: [2, 7, 5], 7: [1, 4, 5], 5: [1, 2, 3]}
    for g, p in places.items():
        others = [h for h, q in places.items() if h != g and nonsquare(q, p)]
        assert others == printed[g] and reduce(xor, others) == 0
    impossible = 0
    for x, y, z in product(range(1, 4), repeat=3):
        if len({x, y, z}) < 3:
            continue
        label = {g: (x if g == 1 else y if g == 2 else z) for g in places}
        # Test all possible choices of the starred Artin entries.
        choices = {1: [(0, 0, 0), (0, 0, 1)],
                   2: [(1, 0, 0), (1, 1, 0)],
                   3: [(0, 1, 1), (1, 1, 1)]}
        permitted = [span(g for g in places if label[g] == t) for t in (3, 2, 1)]
        for table in product(*(choices[label[g]] for g in places)):
            sums = [reduce(xor, (g for g, row in zip(places, table) if row[i]), 0)
                    for i in range(3)]
            assert any(r not in ok for r, ok in zip(sums, permitted))
            impossible += 1
        for g, h in combinations(places, 2):
            assert (label[g] == label[h]) == (g > 2 and h > 2)
    print("Cyclic decomposition example, excluded relabellings and bit choices:", impossible)
    assert nonsquare(41, 17) and nonsquare(13, 5)
    assert sc(-7) == 0 and not nonsquare(-3, 7) and nonsquare(-7, 3)


def graphs():
    total = 0
    for n in range(1, 6):
        edges = list(combinations(range(n), 2))
        for mask in range(1 << len(edges)):
            adj = [0]*n
            for i, (a, b) in enumerate(edges):
                if mask >> i & 1:
                    adj[a] ^= 1 << b
                    adj[b] ^= 1 << a
            forced = reduce(xor, adj)
            cols = [row ^ ((row.bit_count() % 2) << j) for j, row in enumerate(adj)]
            assert cols == [row ^ (forced & (1 << j)) for j, row in enumerate(adj)]
            kernel = [x for x in range(1 << n) if all((c & x).bit_count() % 2 == 0 for c in cols)]
            assert len(kernel)*len(span(cols)) == 1 << n
            if mask == 0:
                assert len(kernel) == 1 << n
            if mask == (1 << len(edges))-1:
                assert len(kernel) == (2 if n % 2 else 1 << (n-1))
            total += 1
    print("Simple labelled graph Laplacians through five vertices:", total)


def unramified_quadratic():
    # Unit squareclasses over Q2(zeta), computed modulo 8. zeta^2 + zeta + 1 = 0.
    def plus(x, y):
        return ((x[0]+y[0]) % 8, (x[1]+y[1]) % 8)

    def mul(x, y):
        a, b = x
        c, d = y
        return ((a*c-b*d) % 8, (a*d+b*c-b*d) % 8)

    def scale(n, x):
        return mul((n, 0), x)
    units = [(a, b) for a, b in product(range(8), repeat=2) if a % 2 or b % 2]
    squares = {mul(x, x) for x in units}

    def cl(x):
        return min(mul(x, s) for s in squares)
    one, eps, u, zeta = (1, 0), (7, 0), (1, 4), (0, 1)
    four = {cl(x) for x in (one, eps, u, scale(-1, u))}
    assert len(four) == 4 and len({cl(t) for t in units}) == 8
    for t in four:
        a, b = scale(-1, t), mul(zeta, t)
        generators = [(cl(scale(-1, a)), cl(mul(a, b))),
                      (cl(mul(a, plus(a, scale(-1, b)))), cl(a))]
        for x in units:
            v, w = plus(x, scale(-4, a)), plus(x, scale(-4, b))
            if mul(x, mul(v, w)) in squares:
                generators.append((cl(v), cl(x)))
        generated = {(cl(one), cl(one))}
        for p, q in generators:
            generated |= {(cl(mul(p, r)), cl(mul(q, s))) for r, s in generated}
        assert generated == set(product(four, repeat=2))
    print("Noncyclic dyadic example: 16 local classes on each of four twists")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    dyadic()
    residue_tables()
    artin_table()
    degree_eight()
    graphs()
    unramified_quadratic()
