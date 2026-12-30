"""Finite linear algebra checks for the reconstruction paper.

Run with Python 3.10+ and assertions enabled. These are models for the
balanced operators and the determinantal equations, not cohomology
computations on a surface and not a test of the dg comparison theorem.
"""
from fractions import Fraction
from itertools import combinations_with_replacement, product
from math import comb


def rank(rows, p=None):
    """Sparse elimination over the rationals or the field with p elements."""
    pivots = {}
    for row in rows:
        a = {i: x % p if p else Fraction(x) for i, x in row.items()}
        while a:
            j = min(a)
            if not a[j]:
                del a[j]
                continue
            if j not in pivots:
                inv = pow(a[j], -1, p) if p else 1/a[j]
                pivots[j] = {i: (x*inv) % p if p else x*inv
                             for i, x in a.items()}
                break
            c = a[j]
            for i, x in pivots[j].items():
                r = a.get(i, 0)-c*x
                if p:
                    r %= p
                if r:
                    a[i] = r
                else:
                    a.pop(i, None)
    return len(pivots)


def basis(n, b):
    # Coefficients in binary forms of degree b, indexed by exponent.
    return tuple(product(range(n), range(b+1)))


def sign(x):
    return int(x > 0)-int(x < 0)


def wedge(x, y):
    i, a = x
    j, b = y
    if i == -1 or j == -1:
        # Optional extra normal line at the point of exponent zero.
        # The first ordinary direction is normal, the others tangent.
        if i == -1:
            return (-1, j, 0), int(j > 0 and b == 0)
        return (-1, i, 0), -int(i > 0 and a == 0)
    return (min(i, j), max(i, j), a+b), sign(j-i)


def balanced(n, b, c, normal=False):
    """Compute all equations for (D x)y = x(D y) in the model."""
    src = basis(n, b)
    dst = basis(n, b+c)+(((-1, 0),) if normal else ())

    def equations():
        for i, j in combinations_with_replacement(range(len(src)), 2):
            rows = {}
            for k, z in enumerate(dst):
                for a, other in ((i, j), (j, i)):
                    key, val = wedge(z, src[other])
                    if val:
                        r = rows.setdefault(key, {})
                        r[a, k] = r.get((a, k), 0)+val
            yield from rows.values()

    dim = len(src)*len(dst)-rank(equations())
    assert dim == c+1
    # Scalar monomials solve the equations and satisfy the product rule.
    def shift(x, t):
        return x[0], x[1]+t

    for x, y in product(src, repeat=2):
        for i in range(c+1):
            assert wedge(shift(x, i), y) == wedge(x, shift(y, i))
            assert wedge(shift(x, i), shift(y, c-i)) == wedge(shift(x, c), y)
    return dim


def monomials(n, d):
    if n == 1:
        yield (d,)
    else:
        for i in range(d+1):
            for m in monomials(n-1, d-i):
                yield (i,)+m


def projective(n, p):
    for i in range(n):
        for tail in product(range(p), repeat=n-i-1):
            yield (0,)*i+(1,)+tail


def evaluate(point, exponents, p):
    val = 1
    for a, j in zip(point, exponents):
        val = val*pow(a, j, p) % p
    return val


def minimum_rank(n, t, p):
    """Trivial dual bundles on P^(n-1). The pairing is a block sum.

    Each block has the catalecticant matrix of the common functional.
    Check all functional lines in a small finite field, as well as the
    tangent rank at every point evaluation.
    """
    src = list(monomials(n, t))
    dst = list(monomials(n, 2*t))
    assert len(dst) == comb(2*t+n-1, n-1)
    index = {x: i for i, x in enumerate(dst)}
    mult = [[index[tuple(a+b for a, b in zip(x, y))] for y in src]
            for x in src]
    points = {}
    for pt in projective(n, p):
        values = tuple(evaluate(pt, e, p) for e in dst)
        lead = next(x for x in values if x)
        points[tuple(x*pow(lead, -1, p) % p for x in values)] = pt
    examined = 0
    hits = 0
    for f in projective(len(dst), p):
        examined += 1
        # The cofactor test at a nonzero entry is equivalent to rank one.
        i, j = next((i, j) for i in range(len(src)) for j in range(len(src))
                    if f[mult[i][j]])
        a = f[mult[i][j]]
        low = all((a*f[mult[r][s]]-f[mult[r][j]]*f[mult[i][s]]) % p == 0
                  for r, s in product(range(len(src)), repeat=2))
        assert low == (f in points)
        if not low:
            continue
        hits += 1
        # Derivatives of the same minors give the affine tangent space.
        rows = []
        for r, s in product(range(len(src)), repeat=2):
            row = {}
            for h, val in ((mult[r][s], a), (mult[i][j], f[mult[r][s]]),
                           (mult[r][j], -f[mult[i][s]]),
                           (mult[i][s], -f[mult[r][j]])):
                row[h] = row.get(h, 0)+val
            rows.append(row)
        assert len(dst)-rank(rows, p) == n
    assert hits == len(points) == (p**n-1)//(p-1)
    return examined, hits


def main():
    cases = 0
    for n, b, c, normal in product((2, 3, 4), (1, 2, 3),
                                   (0, 1, 2, 3), (False, True)):
        balanced(n, b, c, normal)
        cases += 1
    print("Balanced-operator cases over Q:", cases)
    total = 0
    for case in [(2, 3, 5), (3, 2, 2), (3, 1, 5), (4, 1, 3)]:
        cnt, hits = minimum_rank(*case)
        total += cnt
        print("n, t, p =", case, "functional lines =", cnt,
              "point evaluations =", hits)
    print("Total functional lines:", total)


if __name__ == "__main__":
    main()
