#!/usr/bin/env python3
"""Independent finite tests for fixed.tex. Requires only Python 3.10+."""
from itertools import product, permutations
from functools import reduce
from operator import xor


def subgroups(elems, one, prod):
    """Enumerate subgroups by closing each new one-generator extension."""
    trivial = frozenset([one])
    seen, todo = {trivial}, [trivial]
    while todo:
        h = todo.pop()
        for x in elems:
            if x in h:
                continue
            gens = list(h) + [x]
            a, todo_a = set(h), [x]
            while todo_a:
                y = todo_a.pop()
                if y in a:
                    continue
                a.add(y)
                todo_a.extend(prod(y, g) for g in gens)
            b = frozenset(a)
            if b not in seen:
                seen.add(b)
                todo.append(b)
    return seen


def check_graph(p, r):
    # F_p^r in additive notation. Compare fixed-coordinate criterion with
    # recursive graph handling and test every nonzero slope via a support.
    z = (0,) * r
    def add(x, y):
        return tuple((a + b) % p for a, b in zip(x, y))
    spaces = subgroups(list(product(range(p), repeat=r)), z, add)
    slopes = 0
    intervals = 0
    for w in spaces:
        pos = set()
        for i in range(r):
            wi = {x[:i + 1] for x in w}
            v = {x[:-1] for x in wi}
            if len(wi) == p * len(v):
                assert set(product(v, range(p))) == {(x[:-1], x[-1]) for x in wi}
                continue
            assert len(v) == len(wi)
            f = {x[:-1]: x[-1] for x in wi}
            if set(f.values()) == {0}:
                pos.add(i)
            else:
                slopes += 1
                x = next(x for x in f if f[x])
                assert any(x)
                for s in range(1, p):
                    assert tuple(s * u % p for u in x) + (0,) not in wi
        assert pos == {i for i in range(r) if all(x[i] == 0 for x in w)}
        for v in spaces:
            if not v < w:
                continue
            intervals += 1
            lhs = {i for i in range(r) if all(x[i] for x in w - v)}
            rhs = {i for i in range(r) if {x for x in w if not x[i]} == v}
            assert lhs == rhs
            if len(w) > p * len(v):
                assert not lhs
    print(f"F_{p}^{r}: {len(spaces)} subspaces, {slopes} graph tests, {intervals} proper intervals")


def check_s3():
    s = list(permutations(range(3)))
    mult = [[s.index(tuple(a[b[i]] for i in range(3))) for b in s] for a in s]
    g = list(product(range(6), repeat=2))
    def mul(x, y):
        return mult[x[0]][y[0]], mult[x[1]][y[1]]
    one = (0, 0)
    inv = {x: next(y for y in g if mul(x, y) == one) for x in g}
    p = {x for x in g if mul(mul(x, x), x) == one}
    hs = subgroups(g, one, mul)
    checks = 0
    for j in hs:
        assert len(j) % len(j & p) == 0 and len(j) // len(j & p) % 3
        for i in range(2):
            assert (len({x[i] for x in j}) % 3 != 0) == all(x[i] == 0 for x in j & p)
        for h in hs:
            if not h < j:
                continue
            conjugates = {mul(mul(x, y), inv[x]) for x in j for y in h}
            cosets = {frozenset(mul(x, y) for y in h) for x in j}
            for a in (p & j) - {one}:
                lengths = []
                for c in cosets:
                    d, t = c, 0
                    while True:
                        d = frozenset(mul(a, y) for y in d)
                        t += 1
                        if d == c:
                            break
                    lengths.append(t)
                assert (a not in conjugates) == (min(lengths) == 3)
                checks += 1
    assert len(hs) == 60
    print(f"S_3 x S_3: {len(hs)} subgroups, {checks} inertia/coset tests")


def check_rules(n):
    # Encode subsets of [n] as bit strings. A set of subsets is a second bit mask.
    m = 1 << n
    lower = [sum(1 << i for i in range(m) if not i & ~b) for b in range(m)]
    avail = [sum(1 << b for b in range(m) if i & ~b) for i in range(m)]
    for i, a in enumerate(avail):
        assert a.bit_count() == m - (1 << (n - i.bit_count()))
    count = 0
    for losing in range(1, 1 << m, 2):
        if any(lower[b] & ~losing for b in range(m) if losing >> b & 1):
            continue
        top = [b for b in range(m) if losing >> b & 1 and
               not any((losing >> c & 1) and b != c and not b & ~c for c in range(m))]
        target = reduce(xor, (1 << b for b in top))
        for i, a in enumerate(avail):
            assert bool(target & ~a) == bool(losing >> i & 1)
        count += 1
    assert count == [0, 2, 5, 19, 167][n]
    print(f"n={n}: {count} increasing rules false at the empty set, including constant zero")


def main():
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled")
    check_graph(2, 4)
    check_graph(3, 3)
    check_graph(5, 2)
    check_s3()
    for n in range(1, 5):
        check_rules(n)
    print("PASS. These are finite checks only. Arithmetic existence requires the proofs.")


if __name__ == "__main__":
    main()
