"""Small binary linear algebra checks for normal.tex. Run with Python 3."""
from itertools import combinations, product


def rank(vectors):
    """Dimension of the span of bit vectors, over F_2."""
    pivots = {}
    for value in vectors:
        while value:
            column = value.bit_length() - 1
            if column not in pivots:
                pivots[column] = value
                break
            value ^= pivots[column]
    return len(pivots)


def dot(a, b):
    return (a & b).bit_count() & 1


def graph_checks():
    # Coordinates (x,y) on X + X*, with quadratic form x dot y.
    planes = {tuple(sorted((a, b, a ^ b)))
              for a, b in combinations(range(1, 16), 2)}
    singular = [p for p in planes if all(dot(z & 3, z >> 2) == 0 for z in p)]
    complements = [p for p in singular if all(z >> 2 for z in p)]
    assert (len(planes), len(singular), len(complements)) == (35, 6, 2)
    assert not set(complements[0]).intersection(complements[1])

    # Make the prime space X_p + J explicit, then impose its other plane
    # X_p = D z, with D the nonzero alternating matrix of size two.
    # On a relaxed space of dimension four, run through every A and B.
    n = 4
    indices = list(combinations(range(n), 2))
    changes = set()
    count = 0
    for flags in product(range(2), repeat=len(indices)):
        a = [0] * n
        for bit, (i, j) in zip(flags, indices):
            a[i] |= bit << j
            a[j] |= bit << i
        for b, c in product(range(1 << n), repeat=2):
            # The two rows of B are b and c. Project the corrected graph
            # on the old places by solving the equation at p for each e_i.
            cols = []
            for i in range(n):
                y = 1 << i
                ordinary = dot(b, y) + 2 * dot(c, y)
                z = next(z for z in range(4)
                         if ((z & 1) << 1) + (z >> 1) == ordinary)
                cols.append(a[i] ^ ((z & 1) * b) ^ ((z >> 1) * c))
            for i, j in product(range(n), repeat=2):
                predicted = (a[i] >> j) ^ ((b >> i) & (c >> j)) ^ ((c >> i) & (b >> j))
                assert ((cols[i] >> j) ^ predicted) & 1 == 0
            if rank([b, c]) <= 1:
                assert a == cols
            assert all(not (col & (1 << i)) for i, col in enumerate(cols))
            changes.add(sum(((cols[i] ^ a[i]) >> j & 1) << k
                            for k, (i, j) in enumerate(indices)))
            count += 1
    assert rank(changes) == len(indices)
    return len(planes), count, rank(changes)


def translate(pattern, h, size):
    return sum(((pattern >> x) & 1) << (x ^ h) for x in range(size))


def branch_checks():
    # A branch is a binary word x. The distinguished lift on subset C
    # is restricted from the branch where all coordinates in C are zero.
    tests = 0
    for r in range(7):
        size = 1 << r
        indicators = [sum(1 << x for x in range(size) if not x & c)
                      for c in range(size)]
        assert rank(indicators) == size
        for c, f in enumerate(indicators):
            for i in range(r):
                step = 1 << i
                derivative = f ^ translate(f, step, size)
                assert derivative == (indicators[c ^ step] if c & step else 0)
                tests += 1
        # A pattern with augmentation one generates the regular module.
        # Check all patterns in the small groups up through rank three.
        if r <= 3:
            for f in range(1 << size):
                assert (rank(translate(f, h, size) for h in range(size)) == size
                        ) == (f.bit_count() & 1 == 1)
    return tests


def quotient_checks():
    # G = F_2^r x F_2^h acts on the regular module Z of its first
    # factor. Solve all cocycle equations as a binary linear system.
    cases = 0
    for r, h in product(range(5), range(5)):
        size, d = 1 << r, r + h
        steps = [(1 << i) if i < r else 0 for i in range(d)]

        def entry(i, j, x):
            return ((1 << (i * size + x))
                    ^ (1 << (i * size + (x ^ steps[j]))))

        equations = [entry(i, i, x) for i in range(d) for x in range(size)]
        equations += [entry(i, j, x) ^ entry(j, i, x)
                      for i, j in combinations(range(d), 2) for x in range(size)]
        cocycles = d * size - rank(equations)
        coboundaries = [sum(((1 << x) ^ (1 << (x ^ shift))) << (i * size)
                              for i, shift in enumerate(steps))
                        for x in range(size)]
        assert rank(coboundaries) == size - 1
        representatives = [((1 << size) - 1) << (i * size) for i in range(r, d)]
        candidates = coboundaries + representatives
        assert all(dot(row, z) == 0 for row in equations for z in candidates)
        assert rank(candidates) == cocycles == size - 1 + h
        cases += 1
    return cases



def group_checks():
    count = 0
    for d in range(1, 6):
        # Construct all subgroups by saturation under adding one vector.
        spaces = {frozenset({0})}
        for v in range(1, 1 << d):
            spaces.update([h | frozenset(a ^ v for a in h) for h in spaces])
        assert len(spaces) == (0, 2, 5, 16, 67, 374)[d]
        for h in spaces:
            for i in range(d):
                bit = 1 << i
                def project(g):
                    return (g & (bit - 1)) + ((g >> (i + 1)) << i)
                columns = []
                for v in range(1 << d):
                    col = 0
                    for a in h:
                        col ^= 1 << project(v ^ a)
                    columns.append(col)
                expected = 0 if bit in h else (1 << (d - 1)) // len(h)
                assert rank(columns) == expected
                # Columns vanish or are repeated disjoint orbit sums.
                unique = set(columns) - {0}
                assert len(unique) == expected
                assert all(x.bit_count() == len(h) for x in unique)
                assert all(not a & b for a, b in combinations(unique, 2))
                count += 1
    return count


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so that all assertions are checked.")
    planes, graphs, dimension = graph_checks()
    print(f"{planes} local planes, {graphs} graph changes, alternating span {dimension}")
    print(f"{branch_checks()} coordinate differences for the branch bases")
    print(f"{quotient_checks()} products of two elementary groups for the cocycle quotient")
    print(f"{group_checks()} subgroup and permutation-module norm calculations")
