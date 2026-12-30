"""Finite dimension checks for twoforms.tex. Uses only Python's standard library.

These check integer signatures and Fermat labels, with no assertion that
a given array of dimensions is realized in the cohomology of any curve.
"""
from collections import Counter
from itertools import combinations_with_replacement, product


def labels(p):
    return range(1, (p + 1) // 2)


def triple_types(p):
    signatures = set()
    for triple in combinations_with_replacement(range(1, p), 3):
        if sum(triple) % p == 0:
            signatures.add(tuple(int(sum((a * b) % p for a in triple) == p)
                                 for b in labels(p)))
    assert len(signatures) == 2 ** len(labels(p))
    print(f"p={p}, all {len(signatures)} weight-one types occur on Fermat curves")


def choices(p, c, d, b):
    a = (b * c) % p
    for q, t in product(range(d + 1), repeat=2):
        if q > b - 1 or d - q > p - b - 1:
            continue
        if t > a - 1 or d - t > p - a - 1:
            continue
        if (q + t) % d == 0:
            e = (q + t) // d
            yield e, q, t


def check(p):
    counts = Counter()
    ratios = (1, p - 1, 2, 3) if p == 7 else tuple(range(1, p))
    assert set(ratios) | {pow(c, -1, p) for c in ratios} == set(range(1, p))
    for c in ratios:
        for d in range(1, p - 1):
            for rows in product(*(choices(p, c, d, b) for b in labels(p))):
                parity = {(e - b - (b * c) % p) % 2 for b, (e, _, _) in enumerate(rows, 1)}
                if p == 7 and len(parity) > 1:
                    continue
                if all(e == 1 for e, q, t in rows):
                    counts["divisor"] += 1
                elif all(q in (0, d) and t in (0, d) for e, q, t in rows):
                    counts["pure"] += 1
                else:
                    assert d == 2, (p, c, d, rows)
                    for b, (e, q, t) in enumerate(rows, 1):
                        assert q == t == e and b - 1 - q in (0, p - 2 - d)
                    counts["determinant"] += 1
    print(f"p={p}, signature arrays after ratio choice: {dict(counts)}")


def obstruction():
    p, c, d = 11, 2, 3
    for b, (q, t) in enumerate([(0, 0), (1, 2), (0, 0), (1, 2), (3, 3)], 1):
        a = (7 * b) % p
        total = b + (b * c) % p + 9 * a
        assert total % p == 0
        e = total // p - (a - 1)
        assert e == [0, 1, 0, 1, 2][b - 1]
        assert (e, q, t) in set(choices(p, c, d, b))
    print("p=11, rank-three signature data meet all elementary bounds")


def cutoff(p):
    def bound(b, c, h):
        v = (b * c) % p
        if (b + v + h) % 2:
            return min(b + v - 2, 2 * p - b - v - 2)
        return max(min(b, v) - 1, p - 1 - max(b, v))
    return max(min(bound(b, c, h) for b in range(1, p))
               for c in range(2, p - 1) for h in range(2))


if __name__ == "__main__":
    for p in (5, 7):
        triple_types(p)
        check(p)
    obstruction()
    assert cutoff(11) == 4
    for p in (5, 7, 11, 13, 17, 19, 23, 29, 31):
        print(f"p={p}, sufficient common-rank exclusion cutoff {cutoff(p)}")
