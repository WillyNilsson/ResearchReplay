#!/usr/bin/env python3
"""Finite checks for mixed.tex. Pure Python. No number-field oracle."""
from itertools import product


def bits(x):
    while x:
        y = x & -x
        yield y.bit_length() - 1
        x ^= y


def xor(seq):
    answer = 0
    for v in seq:
        answer ^= v
    return answer


def rank(rows):
    pivots = {}
    for value in rows:
        while value:
            i = value.bit_length() - 1
            if i not in pivots:
                pivots[i] = value
                break
            value ^= pivots[i]
    return len(pivots)


def solve(rows, rhs, mask):
    """Gauss-Jordan on an arbitrary principal submatrix."""
    n = len(rows)
    end = 1 << n
    a = {i: (rows[i] & mask) | (end if (rhs >> i) & 1 else 0)
         for i in bits(mask)}
    for j in a:
        pivot = next(i for i in a if i >= j and ((a[i] >> j) & 1))
        a[pivot], a[j] = a[j], a[pivot]
        for i in a:
            if i != j and ((a[i] >> j) & 1):
                a[i] ^= a[j]
    assert all((a[i] & mask) == (1 << i) for i in a)
    return sum(1 << i for i in a if a[i] & end)


def alternating(rows):
    for i, row in enumerate(rows):
        if (row >> i) & 1:
            return False
        for j in bits(row):
            if not (rows[j] >> i) & 1:
                return False
    return True


def path_check(d, old):
    """Build and solve as full binary matrices, not by using the paths."""
    colors = list(bits(old))
    roots = list(range(len(colors)))
    edges, terminals = [], {}
    sets = [m for m in range(1, 1 << d) if old & m]
    for m in sets:
        first = next(bits(m & old))
        last = colors.index(first)
        walk = []
        for j in bits(m ^ (1 << first)):
            walk.extend([j, first])
        for j in walk or [first]:
            edges.append((last, len(colors)))
            last = len(colors)
            colors.append(j)
        terminals[m] = last
    n = len(colors)
    # Construct A, including the transposed block.
    rows = [1 << (i + n) for i in range(n)] + [1 << i for i in range(n)]
    for tail, head in edges:
        rows[head] ^= 1 << (tail + n)
        rows[n + tail] ^= 1 << head
    assert alternating(rows)
    for i, row in enumerate(rows):
        for j in bits(row):
            x, y = colors[i % n], colors[j % n]
            assert x == y or (old & (1 << x)) or (old & (1 << y))
    alpha = sum(1 << i for i in roots)
    solutions = []
    for m in range(1 << d):
        mask = sum(1 << i for i, x in enumerate(colors * 2) if (m >> x) & 1)
        z = solve(rows, alpha, mask)
        assert not z & ~mask
        assert (z & alpha).bit_count() % 2 == 0
        assert all(((z & rows[i]).bit_count() - (alpha >> i)) % 2 == 0
                   for i in bits(mask))
        for s, t in terminals.items():
            assert ((z >> (t + n)) & 1) == int(m & s == s)
        if old & m:
            solutions.append(z)
        else:
            assert z == 0
    assert rank(solutions) == len(sets)
    return 1 << d


def shifts():
    # Coordinates are (v1,v2,w1,w2), first block and second block.
    cnt = 0
    for paired, toggle in product((False, True), repeat=2):
        a = [4, 8, 1, 2]
        if toggle:
            a[0] ^= 2
            a[1] ^= 1
        if paired and not toggle:
            a[2] ^= 8
            a[3] ^= 4
        assert alternating(a) and rank(a) == 4
        for alpha in range(16):
            z = solve(a, alpha, 15)
            assert not (alpha & z).bit_count() % 2
            cnt += 1
    return cnt


def subspaces(d):
    # Every binary subspace, using the last nonzero coordinate.
    if d == 0:
        yield (0,)
        return
    top = 1 << (d - 1)
    for lower in subspaces(d - 1):
        yield lower
        remaining = set(range(top))
        while remaining:
            v = min(remaining)
            coset = [v ^ x for x in lower]
            remaining.difference_update(coset)
            yield lower + tuple(top | x for x in coset)


def field_check(exps):
    d = sum(exps)
    b = len(exps)
    order = list(range(b))
    for j in range(b):
        order.extend([j] * (exps[j] - 1))
    masks = [sum(1 << i for i in range(d) if order[i] == j) for j in range(b)]
    fields = jumps = mixed = 0
    for H in subspaces(d):
        fields += 1
        chars = [w for w in range(1 << d)
                 if all((w & h).bit_count() % 2 == 0 for h in H)]
        assert len(H) * len(chars) == 1 << d
        missed = [0] * b
        n = [0] * b
        for i in reversed(range(d)):
            j = order[i]
            n[j] += 1
            assert missed[j] < n[j]
            prev = (1 << i) - 1
            new = [w for w in chars if w >> i == 1]
            pure = any(not w & ~masks[j] for w in new)
            if new:
                jumps += 1
                # Gal(P/B) is the projection onto the prefix of H.
                tests = {v & prev for v in H if not v & prev & masks[j]}
                for w in new:
                    witness = any((g & w).bit_count() % 2 for g in tests)
                    assert witness != pure
                if not pure:
                    mixed += 1
            if not pure:
                missed[j] += 1
        assert missed == [rank(h & mask for h in H) for mask in masks]
        for j, mask in enumerate(masks):
            c = sum(not w & ~mask for w in chars)
            assert c << missed[j] == 1 << exps[j]
    return fields, jumps, mixed


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    count = sum(path_check(d, old)
                for d in range(1, 5) for old in range(1, 1 << d))
    count += path_check(5, 0b01001)
    print("Principal path systems solved and endpoint indicators verified", count)
    print("Shifted plane systems solved", shifts())
    known = [1, 2, 5, 16, 67, 374, 2825]
    for exps in [(1,), (1, 1), (2, 1), (2, 2), (3, 2),
                 (3, 3), (3, 2, 1), (2, 2, 2), (1,) * 6]:
        f, j, m = field_check(exps)
        assert f == known[sum(exps)]
        print(exps, "fields", f, "quadratic steps", j, "mixed", m)
    print("All checks passed")


if __name__ == "__main__":
    main()
