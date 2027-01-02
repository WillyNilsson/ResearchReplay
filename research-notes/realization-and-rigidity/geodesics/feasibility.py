"""Independent finite checks for Feasibility.tex. Python 3 standard library.
Run with python3 -B feasibility.py. No sampling or tolerance tests.
"""

from itertools import product
from math import gcd


def hall(edges, capacities, terminal):
    """Check all subsets on both sides, with the strictness rule."""
    for side in [(0, 1), (2, 3)]:
        for A in [side[:1], side[1:], side]:
            N = {j for i in A for j in range(4) if (i, j) in edges}
            lower = sum(capacities[i] for i in A if not terminal[i])
            upper = sum(capacities[j] for j in N)
            if lower > upper or (lower == upper and any(terminal[i] for i in set(A) | N)):
                return False
    return True


def brute_table(edges, capacities, terminal):
    """Enumerate flows in fifths on a two-by-two graph.

    A strict Hall test with integer capacities has slack at least 1.
    Replacing each open interval (0,h) with [1/5,h-1/5] therefore works
    whenever strict feasibility holds, since at most four margins occur.
    After scaling by 5 the transportation network has integer capacities.
    """
    lower = [1 if t else 5 * c for c, t in zip(capacities, terminal)]
    upper = [5 * c - t for c, t in zip(capacities, terminal)]
    for x, y in product(range(upper[0] + 1), repeat=2):
        if not lower[0] <= x + y <= upper[0]:
            continue
        if (x and (0, 2) not in edges) or (y and (0, 3) not in edges):
            continue
        # After row zero is assigned, the two entries of row one
        # have independent allowed intervals plus their sum constraint.
        u0, v0 = max(0, lower[2] - x), max(0, lower[3] - y)
        u1 = min(upper[2] - x, upper[1] if (1, 2) in edges else 0)
        v1 = min(upper[3] - y, upper[1] if (1, 3) in edges else 0)
        if u0 <= u1 and v0 <= v1 and max(lower[1], u0 + v0) <= min(upper[1], u1 + v1):
            return True
    return False


def check_tables():
    count = passed = 0
    for bitmask in product((False, True), repeat=4):
        edges = {e for e, flag in zip(product((0, 1), (2, 3)), bitmask) if flag}
        edges |= {(j, i) for i, j in edges}
        for c in product((1, 2), repeat=4):
            for t in product((False, True), repeat=4):
                result = hall(edges, c, t)
                assert result == brute_table(edges, c, t)
                count += 1
                passed += result
    print("two-by-two strict Hall and brute flows", count, "feasible", passed)


def balanced(word):
    for k in range(1, len(word) + 1):
        nums = [word[i:i+k].count("A") for i in range(len(word) + 1 - k)]
        if max(nums) - min(nums) > 1:
            return False
    return True


def totient(n):
    return sum(gcd(n, j) == 1 for j in range(1, n + 1))


def exchange_words(m, left_fixed, right_fixed):
    """Enumerate by merging two rational arithmetic grids.

    Here q is the sum of the periods and alpha=p/q. For a fixed slope
    the word changes only when phase shifts make two events coincide.
    These shifts are integral for integral periods. Half-integral shifts
    sample the open phase cells. Tie phases at a free end are also tried.
    """
    seen = set()
    for q in range(2, 2 * m + 5):
        for p in range(1, q):
            if gcd(p, q) != 1:
                continue
            A, B = 2 * (q - p), 2 * p
            # A common shift of the grids never changes a comparison.
            # Enumerate x_B - x_A, with both phases between zero and period.
            phases = [B - A] if left_fixed else range(1 - A, B)
            for phase in phases:
                a, b = 0, phase
                word = []
                for _ in range(m):
                    if a == b:
                        break
                    if a < b:
                        a += A
                        word.append("A")
                    else:
                        b += B
                        word.append("B")
                if len(word) == m and (not right_fixed or a == b):
                    seen.add("".join(word))
    return seen


def check_words():
    print("length  free  left-fixed  both-fixed")
    for m in range(13):
        free = exchange_words(m, False, False)
        left = exchange_words(m, True, False)
        right = exchange_words(m, False, True)
        both = exchange_words(m, True, True)
        all_words = ("".join(letters) for letters in product("AB", repeat=m))
        assert free == {w for w in all_words if balanced(w)}
        assert len(free) == 1 + sum((m + 1 - j) * totient(j) for j in range(1, m + 1))
        assert left == {w[::-1] for w in right}
        assert len(left) == sum(totient(j) for j in range(1, m + 2))
        assert len(both) == totient(m + 2)
        assert both <= (left & right) and (left | right) <= free
        print("%6d %5d %11d %11d" % (m, len(free), len(left), len(both)))
    assert not balanced("AABB")
    assert balanced("ABAB")


def check_five_cells():
    """For width two, without cuts, compare count obstruction and balance."""
    count = 0
    for word in product("AB", repeat=4):
        # Coordinate appearances run between changes of the same track.
        ends = []
        starts = []
        for track in "AB":
            clock = [0] + [i + 1 for i, t in enumerate(word) if t == track] + [5]
            starts.extend(clock[:-1])
            ends.extend(clock[1:])
        a = sum(s > 0 and t == 2 for s, t in zip(starts, ends))
        e = sum(s == 3 and t < 5 for s, t in zip(starts, ends))
        b = sum(s == 2 and t == 3 for s, t in zip(starts, ends))
        c = starts.count(2) - b
        d = ends.count(3) - b
        assert balanced(word) == (b > 0 or a * e < c * d)
        count += 1
    print("five-cell formula versus width-two balance", count)


if __name__ == "__main__":
    check_tables()
    check_words()
    check_five_cells()
