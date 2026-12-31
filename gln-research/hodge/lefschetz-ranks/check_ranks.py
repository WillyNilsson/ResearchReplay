"""Small independent checks of two linear algebra steps in ranks.tex.

Python >= 3.10, standard library. Run without -O. These computations do not
construct algebraic cycles or decide any instance of a standard conjecture.
"""
from fractions import Fraction as F
from itertools import combinations
from math import comb, factorial as f


def solve(matrix, target):
    """Gauss-Jordan with exact rational arithmetic."""
    rows = [list(map(F, a)) + [F(y)] for a, y in zip(matrix, target, strict=True)]
    for j in range(len(rows)):
        i = next(i for i in range(j, len(rows)) if rows[i][j])
        rows[j], rows[i] = rows[i], rows[j]
        rows[j] = [x/rows[j][j] for x in rows[j]]
        for i in range(len(rows)):
            if i != j:
                rows[i] = [x - rows[i][j]*y for x, y in zip(rows[i], rows[j])]
    return [row[-1] for row in rows]


def wall(r, k, e):
    """Check the inverse coefficient and an exact kernel after rescaling."""
    m = e + k - 1
    n = r + 1
    M = [[comb(m, k+i+j) for j in range(n)] for i in range(n)]
    y = [0]*r + [1]
    sol = solve(M, y)
    expected = F(f(k+2*r-1)*f(k+2*r)*f(e-r-1), f(k+r-1)*f(r)*f(e+k+r-1))
    assert sol[-1] == (-1)**r * expected

    # Take t=1, mu=1. The exceptional value then requires V below.
    V = expected/comb(m, k)
    cross = [-(-1)**r * u for u in y]
    A = [[(-1)**r * comb(m, k)] + cross]
    A += [[a] + [V*c for c in row] for a, row in zip(cross, M)]
    vec = [1] + [(-1)**r*c/V for c in sol]
    assert all(sum(x*y for x, y in zip(row, vec)) == 0 for row in A)



def wedges(n):
    return [list(combinations(range(n), i)) for i in range(n+1)]


def orthogonal(n):
    """Orbits in wedge^i ⊗ wedge^j after diagonal sign changes.

    A pair survives the sign changes exactly when the symmetric difference
    is empty. Common permutations act with positive sign on such pairs.
    """
    W = wedges(n)
    out = {}
    for i, wi in enumerate(W):
        for j, wj in enumerate(W):
            patterns = set()
            for a in wi:
                for b in wj:
                    if not set(a).symmetric_difference(b):
                        patterns.add((len(a), len(b), len(set(a).intersection(b))))
            out[i, j] = len(patterns)
            assert out[i, j] == int(i == j)
    return out


def symplectic(n):
    """Orbits of torus-fixed wedges under permutations of symplectic pairs."""
    assert n % 2 == 0
    out = {}
    for k, basis in enumerate(wedges(n)):
        patterns = set()
        for a in basis:
            if all((w ^ 1) in a for w in a):
                patterns.add(len(a)//2)
        out[k] = len(patterns)
        assert out[k] == int(k % 2 == 0)
    return out


def graded(t, ext, sym):
    """Dimension from a fixed trivial complement, with ext exterior slots."""
    return sum(comb(ext, i)*comb(t-i+sym-1, t-i)
               for i in range(min(t, ext)+1))


def rank(t, classical, even, ext, sym):
    if even:
        return sum(m * graded(t-i, ext, sym) * graded(t-j, ext, sym)
                   for (i, j), m in classical.items() if max(i, j) <= t)
    return sum(m * graded(2*t-i, ext, sym)
               for i, m in classical.items() if i <= 2*t)



def check_cutoffs():
    count = 0
    for even, a, build in ((True, 1, orthogonal), (False, 2, symplectic)):
        tables = {n: build(n) for n in range(2, 11, a)}
        for v in range(2, 8, a):
            for s in (0, a, 2*a):
                if v+s+a > 10:
                    continue
                left, right = tables[v+s], tables[v+s+a]
                for ext in range(4):
                    for sym in (1, 2, 3):
                        def diff(t):
                            return (rank(t, right, even, ext, sym)
                                    - rank(t, left, even, ext, sym))
                        tstar = (v+s)//a + 1
                        assert all(diff(i) == 0 for i in range(tstar))
                        assert diff(tstar) == 1
                        assert diff(v//a + 1) == int(s == 0)
                        count += 1
    print(f"Exterior-power cutoffs in {count} small representations verified.")


if __name__ == "__main__":
    check_cutoffs()
    count = 0
    for r in range(1, 10):
        for k in range(1, 10):
            for extra in (0, 1, 5, 20, 200):
                wall(r, k, r+k+extra)
                count += 1
    print(f"Exact inverse coefficients and rational kernels verified in {count} cases.")
