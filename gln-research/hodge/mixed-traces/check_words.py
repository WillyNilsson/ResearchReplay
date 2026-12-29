"""Finite tests for Mixed Weil traces with geometric correspondences.

Uses exact integers and fractions. The tests exercise elementary matrix steps.
They are independent of any implementation of geometric realizations.
"""

from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import inf


def matmul(a, b):
    cols = list(zip(*b))
    return [[sum(x * y for x, y in zip(row, col)) for col in cols] for row in a]


def trace(a):
    return sum(row[i] for i, row in enumerate(a))


def minors3(a):
    """Lists of minors of each size, including a separate list of principal ones."""
    entries = [v for row in a for v in row]
    ij = list(combinations(range(3), 2))
    two = [a[i][k] * a[j][l] - a[i][l] * a[j][k]
           for (i, j), (k, l) in product(ij, repeat=2)]
    det = a[0][0] * two[8] - a[0][1] * two[7] + a[0][2] * two[6]
    return (entries, two, [det]), (entries[::4], two[::4], [det])


def valuation(v, p):
    if not v:
        return inf
    def order(n):
        k = 0
        while n % p == 0:
            n //= p
            k += 1
        return k
    return order(v.numerator) - order(v.denominator)


def permutation(s):
    return [[int(i == j) for j in range(len(s))] for i in s]


def check_polygons():
    # Degree 2 on (P^1)^3. Every integer matrix on the three indicated lines
    # is realizable by integral linear combinations of products of point classes.
    exps = list(product((-1, 0, 1), repeat=3))
    pairs = list(product(exps, repeat=2)) + [((1, 2, 4), (6, 3, 1))]
    matrices = [permutation(s) for s in permutations(range(3))]
    matrices += [[[1, 1, 0], [1, -1, 1], [1, 1, 2]],
                 [[1, 2, 3], [2, 4, 6], [0, -1, 1]]]
    count = 0
    for p, (a, b) in product((2, 3, 5), pairs):
        slopes = [x + y for x, y in zip(sorted(a), sorted(b))]
        for c in matrices:
            # T = transpose(c) diag(p^b) c diag(p^a)
            t = matmul(list(zip(*c)), [
                [c[i][j] * Q(p) ** (b[i] + a[j]) for j in range(3)]
                for i in range(3)
            ])
            all_minors, principals = minors3(t)
            for s in range(3):
                bound = sum(slopes[:s + 1])
                assert min(valuation(x, p) for x in all_minors[s]) >= bound
                assert valuation(sum(principals[s]), p) >= bound
            if c == permutation((2, 1, 0)) and a == (1, 2, 4):
                assert [valuation(sum(v), p) for v in principals] == [2, 7, 17]
                assert [t[j][j] for j in range(3)] == [p**2, p**5, p**10]
            count += 1
    # A model of strict inequality after specialization u -> p. Before it,
    # the u-orders of the determinantal ideals of [[u,p],[0,u]] are 0, 2.
    for p in (2, 3, 5):
        assert min(valuation(x, p) for x in (p, p, 0, p)) == 1
        assert valuation(p*p, p) == 2
    return count


def kron(a, b):
    return [[x * y for x in r for y in s] for r in a for s in b]


def jordan(lam, n, split):
    # Positive powers of an invertible Jordan block, or its semisimple part.
    return [[lam**n, 0 if split or n == 0 else n * lam ** (n - 1)],
            [0, lam**n]]


def check_trace_words():
    ident = jordan(1, 0, False)
    swap = permutation((0, 2, 1, 3))
    # Swap commutes with diagonal Frobenius but not with the individual blocks.
    count = 0
    for lam, (a, b, c), flags in product(
            (2, 3), product(range(5), repeat=3), product((False, True), repeat=3)):
        u = kron(jordan(lam, a, flags[0]), ident)
        v = kron(ident, jordan(lam, b, flags[1]))
        w = kron(jordan(lam, c, flags[2]), ident)
        word = matmul(matmul(matmul(u, swap), v), w)
        assert trace(word) == 2 * lam ** (a + b + c)
        count += 1
    # The same replacement fails if an arbitrary noncommuting matrix
    # is allowed at the partial-trace step.
    d = [[0, 0], [1, 0]]
    assert trace(matmul(jordan(2, 1, False), d)) == 1
    assert trace(matmul(jordan(2, 1, True), d)) == 0
    return count


def unit_polynomial(slopes, j, p, bound):
    """Choose slot degrees by exhaustive search. Return Q modulo p."""
    d = len(slopes)
    for ks in product(range(3), repeat=d):
        if sum(ks) != j:
            continue
        val = sum(0 if k == 0 else v if k == 2 else min(0, v)
                  for v, k in zip(slopes, ks))
        ties = sum(k == 1 and v == 0 for v, k in zip(slopes, ks))
        if val == bound and (p != 2 or not ties):
            # The 2**ties lowest eigenvalues all normalize to one.
            from math import comb
            n = 2 ** ties
            return [(-1)**i * comb(n, i) % p for i in range(n + 1)]
    # For p=2, all slopes zero and j odd, use the order-three automorphism.
    assert p == 2 and not any(slopes) and j % 2 == 1
    return [1, 1, 1]


def verify_powers(q, p, limit=6):
    assert q[0] == 1 and q[1] % p
    coeffs = [1] + [0] * limit
    seen = set()
    for n in range(1, limit + 1):
        coeffs = [sum(a * coeffs[i-k] for k, a in enumerate(q[:i+1])) % p
                  for i in range(limit+1)]
        seen.update(i for i, a in enumerate(coeffs) if a)
        assert n in seen


def check_shifts():
    cases = 0
    sharp = set()
    for a, d in ((2, 0), (2, 2), (2, 3), (3, 2)):
        rows = list(product((-1, 0, 1), repeat=d))
        arrays = list(product(rows, repeat=a))
        if (a, d) == (2, 2):
            arrays.append(((3, 2), (-4, -1)))
        shifts = [t for t in product(range(-4, 5), repeat=a) if sum(t) == 0]
        for arr in arrays:
            slopes = tuple(map(sum, zip(*map(sorted, arr))))
            vals = sorted(slopes + (0,) * d)
            assert -sum(min(0, s) for s in slopes) == -min(
                sum(vals[:j]) for j in range(2*d + 1))
            for j in range(2*d + 1):
                bound = sum(vals[:j])
                # Direct shifted cost by independent enumeration of legal labels.
                choices = [inds for k in range(max(0, j-d), min(j, d)+1)
                           for inds in combinations(range(d), k)]
                cost = [[sum(row[i] for i in inds) for inds in choices]
                        for row in arr]
                best = max(sum(min(c + t*len(ii) for c, ii in zip(cc, choices))
                               for cc, t in zip(cost, ts)) for ts in shifts)
                assert best == bound
                for p in (2, 3, 5):
                    key = (slopes, j, p)
                    if key not in sharp:
                        verify_powers(unit_polynomial(slopes, j, p, bound), p)
                        sharp.add(key)
                cases += 1
    return cases, len(sharp)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions are active.")
    print("Signed polygon tests:", check_polygons())
    print("Partial semisimplification tests:", check_trace_words())
    print("Signed array/degree tests and distinct sharpness tests:", check_shifts())
