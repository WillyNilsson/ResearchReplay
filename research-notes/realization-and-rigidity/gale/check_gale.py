"""Finite checks for Gale.tex. Python 3.10+ standard library.

The Macaulay tests concern individual zero-dimensional fibers over an
algebraic closure of F_p. They do not prove genericity or monodromy.
"""
from collections import Counter
from itertools import combinations
from math import comb
from random import Random


def parity(xs):
    return (-1)**sum(x > y for i, x in enumerate(xs) for y in xs[i+1:])


def star(g, I):
    """Signed complement followed by inverse exterior symplectic matrix.

    Basis e1,f1,e2,f2,... . We choose e -> f and f -> -e.
    """
    K = [j for j in range(2*g) if j not in I]
    J = [j ^ 1 for j in K]
    sign = parity(list(I) + K) * (-1)**sum(j % 2 == 0 for j in K) * parity(J)
    return tuple(sorted(J)), sign


def exterior(g):
    trace = Counter()
    count = Counter()
    for I in combinations(range(2*g), g):
        J, a = star(g, I)
        K, b = star(g, J)
        assert I == K and a*b == 1
        degree = sum(j % 2 == 0 for j in I)
        assert degree == sum(j % 2 == 0 for j in J)
        count[degree] += 1
        if J == I:
            trace[degree] += a
    assert abs(sum(trace.values())) == 2**g
    normalize = 1 if trace[g] == 1 else -1
    for j in range(g+1):
        assert normalize*trace[j] == comb(g, j)
        assert count[j] == comb(g, j)**2
    for h in range(g+2, 2*g+3):
        if h % 2:
            continue
        b = h//2 - 1
        values = [comb(b, j)*comb(b, g-j) for j in range(g+1)]
        assert sum(values) == comb(h-2, g)
        assert max(2*j-g for j, v in enumerate(values) if v) == h-g-2
    if g >= 3:
        assert 4*comb(2*g-2, g) < comb(2*g, g)
        assert 2**(g+1) < comb(2*g, g)
    return sum(count.values())


def partitions(g):
    """Recover all proper supports of rank > 1 from the bad partitions."""
    r, n = g+1, 2*g+2
    whole = (1 << n) - 1
    all_supports = {}
    for h in range(g+2, n):
        if h % 2 or comb(h-2, g) <= 1:
            continue
        for S in combinations(range(n), h):
            mask = sum(1 << j for j in S)
            bad = {min(b, b ^ whole) for I in combinations(S, r)
                   for b in [sum(1 << j for j in I)]}
            assert len(bad) == comb(h, r)
            # Class of the first omitted element under inseparability.
            occ = (mask ^ whole) & -(mask ^ whole)
            block = whole
            for b in bad:
                block &= b if b & occ else whole ^ b
            assert block == mask ^ whole
            key = tuple(sorted(bad))
            assert key not in all_supports
            all_supports[key] = mask
    return len(all_supports)


def rank(rows, p):
    """Sparse modular Gaussian elimination."""
    basis = {}
    for row in rows:
        a = {i:x % p for i, x in enumerate(row) if x % p}
        while a:
            pivot = min(a)
            if pivot not in basis:
                factor = pow(a[pivot], -1, p)
                basis[pivot] = {i:x*factor % p for i, x in a.items()}
                break
            factor = a[pivot]
            for i, x in basis[pivot].items():
                c = (a.get(i, 0) - x*factor) % p
                if c:
                    a[i] = c
                else:
                    a.pop(i, None)
    return len(basis)


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def isotropic(r, rng, p):
    # L is the graph of i times a product of orthogonal reflections.
    e = [[int(i == j) for j in range(r)] for i in range(r)]
    o = e
    for _ in range(r+2):
        v = [rng.randrange(p) for _ in range(r)]
        if not dot(v, v) % p:
            continue
        t = 2 * pow(dot(v, v), -1, p)
        o = [[(b-t*dot(a, v)*z) % p for b, z in zip(a, v)] for a in o]
    ii = next(x for x in range(p) if (x*x+1) % p == 0)
    L = [a + [ii*b % p for b in row] for a, row in zip(e, o)]
    assert all(dot(a, b) % p == 0 for a in L for b in L)
    return L


def monomials(d, n):
    if n == 1:
        yield (d,)
    else:
        for i in range(d+1):
            for m in monomials(d-i, n-1):
                yield (i,)+m


def hilbert(g, seed, p=10009):
    """Choose u=x^2 with all coordinates nonzero. Put z=xy.

    The tangent fiber conditions become z in L and z^2/u in L,
    invariant under adding a multiple of u. Work on L/<u>.
    """
    assert p % 4 == 1 and all(p % k for k in range(2, 101))
    r, rng = g+1, Random(seed)
    while True:
        L = isotropic(r, rng, p)
        if all(rank(M, p) == r for M in combinations(zip(*L), r)):
            break
    while True:
        coeff = [1]+[rng.randrange(p) for _ in range(g)]
        u = [dot(coeff, col) % p for col in zip(*L)]
        if all(u):
            break
    # a(z,z)=sum_i a_i z_i^2/u_i for a running through a basis
    # of L modulo the relation a=u.
    B = L[1:]
    dinv = [pow(x, -1, p) for x in u]
    equations = []
    for a in B:
        vals = {}
        for j in range(g):
            for k in range(g):
                m = tuple(int(i == j)+int(i == k) for i in range(g))
                val = sum(v*x*y*w for v, x, y, w in
                          zip(a, B[j], B[k], dinv))
                vals[m] = (vals.get(m, 0) + val) % p
        equations.append(vals)
    series = [1, g]
    for d in range(2, g+2):
        columns = {x:i for i, x in enumerate(monomials(d, g))}
        rows = []
        for m in monomials(d-2, g):
            for Q in equations:
                row = [0]*len(columns)
                for n, val in Q.items():
                    row[columns[tuple(x+y for x, y in zip(n, m))]] = val
                rows.append(row)
        series.append(len(columns)-rank(rows, p))
    assert series == [comb(g, j) for j in range(g+2)]
    return series


def six_lines():
    # The 32 lines on the six-coordinate evaluation K3. A coordinate
    # scaling common to every line may be dropped for intersections.
    p, g = 101, 2
    lines = []
    signs = []
    for mask in range(32):
        v = [(-1)**((mask >> j) & 1) for j in range(6)]
        lines.append([v, [j*x for j, x in enumerate(v)]])
        signs.append((-1)**mask.bit_count())
    for i, line in enumerate(lines):
        # Self-intersection -2 by adjunction. Distinct meeting lines
        # on the smooth surface are transverse.
        gram = []
        for j, other in enumerate(lines):
            if i == j:
                gram.append(-2)
            else:
                r = rank(line + other, p)
                assert r in (3, 4)
                gram.append(int(r == 3))
        assert gram.count(1) == 6
        assert dot(gram, signs) == -(2**(g+1))*signs[i]


if __name__ == "__main__":
    print("Exterior wedges checked (g=2..9):",
          sum(exterior(g) for g in range(2, 10)))
    print("Distinct proper supports with rank>1, g=2..6:",
          [partitions(g) for g in range(2, 7)])
    six_lines()
    print("Six-coordinate K3: 32 lines, six neighbors per line, sign eigenvalue -8")
    print("Tangent fiber Hilbert functions over F_10009:")
    for g in range(2, 6):
        series = [hilbert(g, 317*g+j) for j in range(5)]
        assert all(t == series[0] for t in series)
        print(f"  g={g}, five samples, {series[0]}, length {sum(series[0])}")
