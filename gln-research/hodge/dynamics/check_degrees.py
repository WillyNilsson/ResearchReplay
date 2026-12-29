"""Exact finite checks for Multidegrees and cohomological growth.

Run with Python 3.10+ and assertions enabled. No third-party dependencies.
The examples exercise identities. They cannot verify geometric theorems.
"""
from functools import lru_cache, reduce
from itertools import combinations, permutations, product
from math import factorial, prod

if not __debug__:
    raise RuntimeError("Run without -O so assertions are active")


def matrix(n, f):
    return tuple(tuple(f(i, j) for j in range(n)) for i in range(n))


def identity(n):
    return matrix(n, lambda i, j: int(i == j))


def mul(a, b):
    return matrix(len(a), lambda i, j: sum(a[i][k] * b[k][j] for k in range(len(a))))


def minus(a, b):
    return matrix(len(a), lambda i, j: a[i][j] - b[i][j])


def mass(a):
    return sum(abs(x) for row in a for x in row)


def minor(a, I, J):
    def term(indices):
        inversions = sum(i > j for i, j in combinations(indices, 2))
        return (-1) ** inversions * prod(a[i][j] for i, j in zip(I, indices))
    return sum(term(indices) for indices in permutations(J))


def compound(a, k):
    indices = list(combinations(range(len(a)), k))
    return matrix(len(indices), lambda i, j: abs(minor(a, indices[i], indices[j])))


# Exponent matrices of torus maps, source rows and target columns.
# The unsigned k-minors give the graph pullback on H^(2k)((P^1)^n).
# Projection to chosen torus coordinates counts solutions of a monomial
# system with scheme-theoretic multiplicities, including inseparable ones.
letters = (
    ((1, 1, 0), (0, 1, -1), (0, 0, 1)),
    ((1, -1, 0), (0, 1, 1), (0, 0, 1)),
    ((0, 1, 0), (1, 0, 1), (1, 0, -1)),
)
assert all(minor(a, range(3), range(3)) for a in letters)


@lru_cache(maxsize=None)
def actions(w):
    a = reduce(mul, (letters[i] for i in w), identity(3))
    return tuple(compound(a, k) for k in range(4))


def check_words():
    pairs = triples = nonfunctorial = mixed = 0
    for m in range(2, 8):
        for w in product(range(len(letters)), repeat=m):
            for k in (1, 2):
                def T(i, j):
                    return actions(w[i:j])[k]

                for i in range(1, m):
                    a, b = T(0, i), T(i, m)
                    ordinary = mul(a, b)
                    defect = minus(ordinary, T(0, m))
                    # Entrywise triangle inequality after Cauchy-Binet.
                    assert min(map(min, defect)) >= 0
                    assert mass(T(0, m)) <= mass(a) * mass(b)
                    pairs += 1
                    nonfunctorial += int(mass(defect) > 0)

                for i, j in combinations(range(1, m), 2):
                    a, b, c = T(0, i), T(i, j), T(j, m)
                    # Compare left and right first differences on arbitrary
                    # blocks. Here the gamma normalization uses matrix mass.
                    left = minus(minus(T(0, m), mul(a, T(i, m))),
                                 mul(minus(T(0, j), mul(a, b)), c))
                    right = minus(minus(T(0, m), mul(T(0, j), c)),
                                  mul(a, minus(T(i, m), mul(b, c))))
                    assert left == right
                    assert mass(left) <= 4 * mass(a) * mass(b) * mass(c)
                    triples += 1
                    mixed += int(mass(left) > 0)
    print(f"{pairs} block pairs ({nonfunctorial} nonzero defects)")
    print(f"{triples} block triples ({mixed} nonzero mixed differences)")


def volumes(rows):
    # Volume data on (P^1)^m. Entry d[a] is int prod H_i^a_i.
    l = len(rows[0])
    result = {}
    for cols in product(range(l), repeat=len(rows)):
        value = prod(row[col] for row, col in zip(rows, cols))
        if value:
            a = tuple(cols.count(i) for i in range(l))
            result[a] = result.get(a, 0) + value
    return {a: value * prod(factorial(i) for i in a)
            for a, value in result.items()}


def check_half(rows):
    m, l = len(rows), len(rows[0])
    d = volumes(rows)
    support = [sum(any(row[i] for i in J) for row in rows)
               for J in combinations_of_all_sizes(l)]
    count = zeros = 0
    for j in compositions(2*m, l):
        b = tuple(x // 2 for x in j)
        odd = [i for i in range(l) if j[i] % 2]
        s = len(odd) // 2
        # Square g(v) after extracting b, using all available monomials.
        g = {}
        for a, value in d.items():
            r = tuple(x-y for x, y in zip(a, b))
            if min(r) >= 0 and not any(r[i] for i in range(l) if i not in odd):
                g[r] = value * factorial(s) // prod(factorial(x) for x in r)
        target = tuple(x % 2 for x in j)
        actual = sum(x*y for a, x in g.items() for e, y in g.items()
                     if tuple(p+q for p, q in zip(a, e)) == target)
        predicted = 0
        for I in combinations(odd, s):
            a = tuple(x + int(i in I) for i, x in enumerate(b))
            e = tuple(x-y for x, y in zip(j, a))
            predicted += factorial(s)**2 * d.get(a, 0) * d.get(e, 0)
        assert actual == predicted
        # Independently test feasibility of the half-vector by checking
        # every subset of columns against the rows meeting it (Hall).
        feasible = all(sum(j[i] for i in J) <= 2 * bound for J, bound in
                       zip(combinations_of_all_sizes(l), support))
        assert (actual > 0) == feasible
        count += 1
        zeros += int(not feasible)
    return count, zeros


def compositions(m, l):
    if l == 1:
        yield (m,)
    else:
        for i in range(m + 1):
            for rest in compositions(m-i, l-1):
                yield (i, *rest)


def combinations_of_all_sizes(l):
    for k in range(l + 1):
        yield from combinations(range(l), k)


if __name__ == "__main__":
    check_words()
    examples = [
        ((1, 0, 3, 0, 0, 0), (0, 1, 2, 0, 3, 1), (0, 0, 0, 5, 0, 2)),
        ((1, 0, 1, 0), (2, 0, 0, 1), (0, 1, 0, 2), (1, 1, 4, 1)),
        ((1, 3, 2, 0, 1), (0, 2, 1, 0, 0), (2, 0, 1, 0, 1),
         (0, 0, 0, 3, 0), (1, 2, 5, 1, 3)),
        ((1, 2, 3, 4), (4, 2, 1, 3), (2, 3, 1, 4), (1, 7, 5, 2)),
    ]
    total, vanishing = map(sum, zip(*(check_half(rows) for rows in examples)))
    print(f"{total} half-integral coefficient tests ({vanishing} vanishing)")
