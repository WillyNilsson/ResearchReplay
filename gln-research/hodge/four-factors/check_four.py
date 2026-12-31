#!/usr/bin/env python3
"""Finite arithmetic checks for Four factors and split determinants.

Python 3 standard library. No data downloads. They check the list of
width-one nodes, the integer optimization and the signs used in the
three-slot construction. They do not prove the tensor or geometric claims.
"""
from fractions import Fraction as Q


def solve(a, b):
    """Solve Ax=b over Q by elimination."""
    rows = [list(map(Q, row + [x])) for row, x in zip(a, b)]
    for i, row in enumerate(rows):
        if not row[i]:
            j = next(j for j in range(i + 1, len(a)) if rows[j][i])
            rows[i], rows[j] = rows[j], rows[i]
            row = rows[i]
        t = row[i]
        rows[i] = row = [x / t for x in row]
        for j, target in enumerate(rows):
            if i != j and target[i]:
                rows[j] = [x - target[i] * y for x, y in zip(target, row)]
    return [row[-1] for row in rows]


def cartan(t, l):
    """Bourbaki numbering, entry ij = simple root i on coroot j."""
    a = [[2 * int(i == j) for j in range(l)] for i in range(l)]
    edges = [(i, i + 1) for i in range(1, l)]
    if t == "D":
        edges[-1] = (l - 2, l)
    if t == "E":
        edges[:2] = [(1, 3), (2, 4)]
    for i, j in edges:
        a[i - 1][j - 1] = a[j - 1][i - 1] = -1
    if t == "B":
        a[-2][-1] = -2
    if t == "C":
        a[-1][-2] = -2
    if t == "F":
        a[1][2] = -2
    if t == "G":
        a[1][0] = -3
    return a


def roots(a):
    """Enumerate roots in the simple root basis by simple reflections."""
    l = len(a)
    todo = [tuple(int(i == j) for j in range(l)) for i in range(l)]
    seen = set(todo)
    while todo:
        r = todo.pop()
        for j in range(l):
            s = list(r)
            s[j] -= sum(r[i] * a[i][j] for i in range(l))
            s = tuple(s)
            if s not in seen:
                seen.add(s)
                todo.append(s)
    return seen


def opposite(a, i):
    """Dual fundamental weight by reflection into the antidominant chamber."""
    l = len(a)
    w = [int(i == j) for j in range(l)]
    while max(w) > 0:
        j = next(j for j, t in enumerate(w) if t > 0)
        w = [x - w[j] * y for x, y in zip(w, a[j])]
    assert sorted(w) == [-1] + [0] * (l - 1)
    return w.index(-1)


def listed(t, l):
    if t == "A":
        return {p: (set(range(1, l + 1)) if p in (1, l) else {1, l})
                for p in range(1, l + 1)}
    if t == "B":
        return {1: {l}}
    if t == "C":
        return {l: {1}}
    if t == "D":
        if l == 4:
            return {p: {1, 3, 4} - {p} for p in (1, 3, 4)}
        return {1: {l - 1, l}, l - 1: {1}, l: {1}}
    if t == "E" and l == 6:
        return {1: set(), 6: set()}
    if t == "E" and l == 7:
        return {7: set()}
    return {}


def check_root_data():
    types = [(t, l) for t, start in zip("ABCD", (1, 3, 2, 4))
             for l in range(start, 19)]
    types += [("E", 6), ("E", 7), ("E", 8), ("F", 4), ("G", 2)]
    checks = 0
    for t, l in types:
        a = cartan(t, l)
        rs = roots(a)
        dual = [opposite(a, j) for j in range(l)]
        obtained = {}
        for i in range(l):
            if max(r[i] for r in rs) != 1:
                continue
            h = solve(a, [int(i == j) for j in range(l)])
            widths = [v + h[dual[j]] for j, v in enumerate(h)]
            assert all(x.denominator == 1 and x > 0 for x in widths)
            obtained[i + 1] = {j + 1 for j, v in enumerate(widths) if v == 1}
            if t == "E":
                want = [2, 2, 3, 4, 3, 2] if l == 6 else [2, 3, 4, 6, 5, 4, 3]
                assert widths == want
            if t == "A":
                for j, v in enumerate(widths, 1):
                    assert v == min(i + 1, l - i, j, l + 1 - j)
            checks += l
        assert obtained == listed(t, l), (t, l, obtained)
    print(f"Root systems {len(types)}, fundamental widths {checks}")


def check_bounds():
    pairs = degrees = 0
    for g in range(4, 80):
        for m in set(range(1, 21)) | {g, g + 1, 2 * g}:
            # Maximize the unitary example p with d=p+q and p-q extra slots.
            pmax = max(p for p in range(2, g - 1) for q in range(2, p + 1)
                       if p + q <= g and p - q <= m * (g - p - q))
            expected = (m * (g - 2) + 2) // (m + 1)
            assert pmax == expected >= g // 2
            assert pmax <= max(2, g - 3)
            if m >= max(1, g - 5):
                assert pmax == max(2, g - 3)
            pairs += 1
            for j in range(2, m * g - 1):
                p = min(j, m * g - j, expected)
                assert p >= 2 and p + 2 <= g
                assert p - 2 <= m * (g - p - 2)
                assert j + p <= m * g
                degrees += 1
    print(f"Dimension and power pairs {pairs}, codimensions {degrees}")


def check_signs():
    count = 0
    for r in range(2, 33):
        for sign in (-1, 1):
            # One distinguished sign opposite to all r-1 others.
            shifts = {j: -(j - 1) * sign for j in range(1, r + 1)}
            for j in range(2, r + 1):
                w = {(j - 2) * sign}
                if j != r:
                    w.add(j * sign)
                assert {x + shifts[j] for x in w} <= {-1, 1}
                assert abs(shifts[j] - shifts[j - 1]) == 1
                count += 1
    # In a partial product, all but at most one factor are inactive.
    for m in range(2, 20):
        for active in range(m + 1):  # zero means no active factor
            for sign in (-1, 1):
                for mixed in (Q(0), Q(1, 2), Q(-2, 3), Q(3, 5)):
                    value = lambda i: mixed if i == active else sign
                    prefix = lambda j: mixed if 1 <= active <= j else sign
                    for j in range(2, m + 1):
                        assert abs(prefix(j) - prefix(j-1) - value(j)) == 1
                        count += 1
    print(f"Exterior and prefix sign tests {count}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions are active")
    check_root_data()
    check_bounds()
    check_signs()
