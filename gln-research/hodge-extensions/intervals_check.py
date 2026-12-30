"""Two exact counts of product-pencil positions, including collapsed intervals."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, gcd, prod
from random import Random


def frac(x):
    return x % 1


def flags(data):
    a, n, e = data
    assert min(n) < 0 < max(n) and sum(n) == 0
    assert all(0 <= x < 1 and (x or m) for x, m in zip(a, n))
    assert len(a) == len(n) >= 3 and sum(a) >= 1 and sum(a) % 1 == 0
    d = int(sum(a))-1
    lower = [Q(-1)]*d + sorted((x+j)/(-m) for x, m in zip(a, n)
                               for j in range(-m))
    upper = sorted((1-x+j)/m for x, m in zip(a, n)
                   for j in range(m)) + [Q(2)]*d
    assert len(lower) == len(upper)
    pairs = list(zip(lower, upper))
    assert all(x <= y for x, y in pairs)
    return list(combinations(pairs, e))


def direct(rows):
    # A tuple qualifies by all distinct-row comparisons, including
    # comparisons between distinct copies of a repeated row.
    selected = 0
    for blocks in product(*(flags(row) for row in rows)):
        row = sum(blocks, ())
        selected += all(x < w for i, (x, y) in enumerate(row)
                        for j, (z, w) in enumerate(row) if i != j)
    return selected - prod(comb(int(sum(a))-1, e) for a, n, e in rows)


def sweep(rows):
    walls = {Q(0), Q(1)}
    for a, n, e in rows:
        for x, m in zip(a, n):
            if m:
                walls.update(frac((j-x)/m) for j in range(abs(m)))
    cuts = sorted(walls)

    def degrees(q):
        return [int(sum(frac(x + m*q) for x, m in zip(a, n)))-1
                for a, n, e in rows]

    def count(ds, skip=-1):
        return prod(comb(max(0, d), row[2]) for i, (d, row)
                    in enumerate(zip(ds, rows)) if i != skip)

    total = -count(degrees(Q(0)))
    positive = False
    collapsed = 0
    for c, b in zip(cuts, cuts[1:]):
        inside = count(degrees((c+b)/2))
        positive |= inside > 0
        total += inside
        if c:
            at = degrees(c)
            total -= count(at)
            for i, d in enumerate(at):
                if d == -1 and rows[i][2] == 1:
                    collapsed += count(at, skip=i)
    total += collapsed
    assert (total > 0) == positive and total >= 0
    return total, collapsed


def test(rows):
    count, isolated = sweep(rows)
    assert direct(rows) == count, rows
    return count, isolated


def six(a, b):
    return [([a]*3+[b]*3, [1]*3+[-1]*3, 2),
            ([frac(-a), frac(-b), frac(a+b)], [-1, 1, 0], 1)]


def repeated(p, x, direction):
    return [x]*p+[frac(-p*x)], [direction]*p+[-p*direction], 1


def short(x, p, k, sign):
    y = frac(Q(1, 2)+sign*x)
    n = [-1, -1, 2] if sign == -1 else ([-2, -2, 4] if k == 4 else [-2, 3, -1])
    c = [0, Q(1, 2), Q(1, 2)] if n[1] == 3 else [0]*3
    return [repeated(p, x, 1), repeated(k, y, sign),
            ([frac(z+m*x) for m, z in zip(n, c)], n, 1)]



if __name__ == "__main__":
    half = [Q(1, 2)]*4
    example = [(half, [1, 1, -1, -1], 1), (half, [2, -2, 0, 0], 1)]
    assert test(example) == (4, 1)
    print("Resonant example: 4 after adjunction, 1 isolated position")
    cases = 0
    for m in range(3, 43, 3):
        for v in range(1, m):
            a = Q(v, m)
            for c in [Q(1, 3), Q(2, 3)]:
                b = frac(c-a)
                if b:
                    assert test(six(a, b))[0] == 0
                    cases += 1
    print("Exterior tests of the six-mark family", cases)
    cases = 0
    for v in range(1, 43):
        x = Q(v, 43)
        for p, k in [(4, 4), (4, 3), (5, 3), (6, 3), (7, 3), (8, 3)]:
            for sign in (-1, 1):
                assert (test(short(x, p, k, sign))[0] == 0) == (p <= 6)
                cases += 1
    print("Moving rows at denominator 43, including failure beyond p=6:", cases)
    cases = 0
    for v in range(1, 14):
        if gcd(v, 14) == 1:
            assert test(short(frac(Q(v, 7)), 4, 4, 1))[0] == 0
            cases += 1
    print("Orders 7,14,7 counterexample orbit", cases)
    gen = Random(301226)
    isolated = 0
    for z in range(540):
        rows = []
        for j in range(2+z % 2):
            k = gen.randrange(3, 7)
            N = gen.choice([2, 3, 4, 5, 7, 8, 12])
            while True:
                a = [Q(gen.randrange(N), N) for _ in range(k-1)]
                a.append(frac(-sum(a)))
                n = [gen.randrange(-2, 3) for _ in range(k-1)]
                n.append(-sum(n))
                if any(a) and any(n) and all(x or m for x, m in zip(a, n)):
                    break
            rows.append((a, n, 2 if j == 0 and z % 4 == 0 else 1))
        isolated += test(rows)[1]
    print("540 additional exact tests. Isolated positions:", isolated)

