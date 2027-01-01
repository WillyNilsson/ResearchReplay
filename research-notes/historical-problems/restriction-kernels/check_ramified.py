"""Finite checks for ramified.tex. Run with python3 -I check_ramified.py.

The examples test the binary descent and local counts used in the proof.
They do not test the existence statements for number fields.
"""

from itertools import product
from math import comb


def require(condition):
    if not condition:
        raise AssertionError("finite check failed")


def transvection(x):
    return x ^ (x >> 1)


def check_transvection():
    # Coordinates on M use the two low bits, the first is the fixed line.
    M = range(4)
    require(all(transvection(transvection(x)) == x for x in M))
    kernel = {x for x in M if x == transvection(x)}
    image = {x ^ transvection(x) for x in M}
    require(kernel == image == {0, 1})
    # In a split marked branch with transvection Frobenius, every binary
    # inertia reading satisfying the tame relation has trivial projection.
    for q in (3, 5, 7):
        for x in M:
            if transvection(x) == (q % 2) * x:
                require(x >> 1 == 0)


def compose(g, h):
    return tuple(g[h[i]] for i in range(len(h)))


def permute(g, v):
    return sum(((v >> i) & 1) << g[i] for i in range(len(g)))


def check_stabilizer_cocycles():
    # The dihedral action on four vertices is transitive with a nontrivial
    # point stabilizer. Enumerate cocycles on both generators and then
    # check every possible stabilizer relation against coboundaries.
    identity = (0, 1, 2, 3)
    rotation = (1, 2, 3, 0)
    reflection = (0, 3, 2, 1)
    count = passed = 0
    for vr, vs in product(range(16), repeat=2):
        values = {identity: 0}
        queue = [identity]
        consistent = True
        while queue:
            g = queue.pop()
            for h, val in ((rotation, vr), (reflection, vs)):
                gh = compose(g, h)
                test = values[g] ^ permute(g, val)
                if gh in values:
                    if values[gh] != test:
                        consistent = False
                else:
                    values[gh] = test
                    queue.append(gh)
        if not consistent:
            continue
        require(len(values) == 8)
        count += 1
        stabilizers_vanish = all(
            not (v >> i & 1)
            for g, v in values.items()
            for i in range(4)
            if g[i] == i
        )
        coboundary = any(
            all((permute(g, alpha) ^ alpha) == v for g, v in values.items())
            for alpha in range(16)
        )
        require(stabilizers_vanish == coboundary)
        passed += int(coboundary)
    require((count, passed) == (16, 8))
    return count, passed


def linear_sum(columns, flags):
    out = 0
    for i, column in enumerate(columns):
        if (flags >> i) & 1:
            out ^= column
    return out


def check_augmentation():
    # The earlier fixed transvection prime, an earlier singleton, and
    # an even earlier inertia pattern correspond to the first three bits.
    # The following two bits give the columns for alpha. Three unknown
    # prime factors have just one relation modulo those five columns.
    old = [1, 2, 4]
    alpha = [8, 16]
    unknown = [32, 64, 32 ^ 64 ^ 1 ^ 2]
    all_unknown = len(unknown)
    for subset in range(1, (1 << all_unknown) - 1):
        require(linear_sum(unknown, subset) >= 32)
    columns = old + alpha + unknown
    solutions = [s for s in range(1 << len(columns)) if not linear_sum(columns, s)]
    augmentation = 1 | 2 | (7 << 5)
    require(solutions == [0, augmentation])
    # In the residual quotient the first coefficient is forced to vanish.
    require([s for s in solutions if not (s & 1)] == [0])
    # On a trivial two-dimensional module the ambiguity can be removed
    # independently in both coordinates by the same norm character.
    for x, y in product(solutions, repeat=2):
        require((x & 1) * augmentation == x)
        require((y & 1) * augmentation == y)


def check_directions():
    # Compare exact fractions for the two local models with the uniform
    # estimate on each affine line whose two vectors are independent.
    cases = 0
    for p in (5, 7, 11, 13):
        squares = {i * i % p for i in range(1, p)}
        for form in (lambda x, y: x**3 * y,
                     lambda x, y: x * (x - y) * (x - 2 * y) * (x - 3 * y)):
            for positive in (True, False):
                allowed = {
                    (x, y)
                    for x, y in product(range(p), repeat=2)
                    if form(x, y) % p and ((form(x, y) % p in squares) == positive)
                }
                for a, b, x, y in product(range(p), repeat=4):
                    if (a * y - b * x) % p:
                        hits = sum(
                            ((x + t * a) % p, (y + t * b) % p) in allowed
                            for t in range(p)
                        )
                        require(hits * (p - 1) <= len(allowed))
                        cases += 1
    return cases


def check_sieve_bounds():
    # Inclusion-exclusion for three blocks. A monomial in a lower bound
    # may have at most one block reaching the corresponding odd cutoff.
    cutoffs = (2, 4, 6)
    for sizes in product(range(10), repeat=len(cutoffs)):
        upper = [
            sum((-1)**j * comb(n, j) for j in range(c + 1))
            for n, c in zip(sizes, cutoffs)
        ]
        differences = [comb(n, c + 1) for n, c in zip(sizes, cutoffs)]
        hi = upper[0] * upper[1] * upper[2]
        lo = hi - sum(
            differences[i] * upper[(i + 1) % 3] * upper[(i + 2) % 3]
            for i in range(3)
        )
        require(lo <= int(not any(sizes)) <= hi)


def closure(table, gens):
    found, pending = {0}, [0]
    while pending:
        i = pending.pop()
        for j in gens:
            e = table[i][j]
            if e not in found:
                found.add(e)
                pending.append(e)
    return frozenset(found)


def check_chain_crossings():
    # c=0, G=C2, two bits in each block (theta and final).
    # All normal subgroups, including ones projecting to the
    # nontrivial old automorphism without containing a pure lift.
    order = range(32)
    def mul(g, h):
        b = h & 15
        if g & 16:
            b = (b >> 2) | ((b & 3) << 2)
        return g ^ b ^ (h & 16)
    table = [[mul(g, h) for h in order] for g in order]
    center = {g for g in order if table[g] == [table[h][g] for h in order]}
    require(center == {0, 5, 10, 15})
    first = frozenset([0])
    groups, pending = {first}, [first]
    while pending:
        H = pending.pop()
        for g in order:
            if g in H:
                continue
            K = closure(table, (*H, g))
            if K not in groups:
                groups.add(K)
                pending.append(K)
    normals = [H for H in groups if all(
        {mul(g, h) for h in H} == {mul(h, g) for h in H} for g in order)]
    above = [H for H in normals if max(H) >= 16]
    for H in normals:
        require(H == first or len(H & center) >= 2)
    for H in above:
        require(center <= H)
    require(any(16 not in H for H in above))
    # A nonnormal subgroup can skip this test.
    require(any(max(H) >= 16 and not (center <= H) for H in groups))
    return len(groups), len(normals), len(above)

def tree_group(height):
    if not height:
        return [(0,)]
    branch = tree_group(height - 1)
    n = 1 << (height - 1)
    return [tuple(x + t*n for x in a) + tuple(x + (1-t)*n for x in b)
            for a, b, t in product(branch, branch, (0, 1))]


def check_diagonal():
    # c=2, G=C2. Test every swapping lift on eight indices
    # at the last layer, and compute the center at each height.
    for depth in (1, 2, 3):
        group = tree_group(depth)
        require(len(group) == 1 << ((1 << depth) - 1))
        center = [g for g in group if all(
            compose(g, h) == compose(h, g) for h in group)]
        require(set(center) == {tuple(i ^ b for i in range(1 << depth)) for b in (0, 1)})
    count = 0
    for a, b in product(tree_group(2), repeat=2):
        g = tuple(x + 4 for x in a) + b
        require(permute(g, 15) ^ 15 == 255)
        count += 1
    return count


if __name__ == "__main__":
    check_transvection()
    count, passed = check_stabilizer_cocycles()
    check_augmentation()
    lines = check_directions()
    check_sieve_bounds()
    print(f"Checked {count} dihedral cocycles, {passed} coboundaries.")
    print(f"Checked {lines} local direction counts and 1000 sieve patterns.")
    print("Transvection and augmentation checks passed.")

    all_groups, normal, crossing = check_chain_crossings()
    print(f"Checked {all_groups} subgroups, {normal} normal, {crossing} crossing.")
    print(f"Centers through height 3 and {check_diagonal()} block-swapping lifts passed.")
