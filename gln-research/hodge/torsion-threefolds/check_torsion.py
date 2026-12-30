"""Finite consistency tests in the numerical model of torsion.tex."""
from itertools import product
from math import gcd

from sympy import Matrix, diag, eye


def elliptic():
    # y^2 + y = x^3 + 2x
    b2, b4, b6, b8 = 0, 4, 1, -4
    delta = -b2**2*b8 - 8*b4**3 - 27*b6**2 + 9*b2*b4*b6
    c4 = b2**2 - 24*b4
    assert (delta, c4) == (-7**2 * 11, -96)
    assert gcd(c4, delta) == 1
    for p, count in [(2, 3), (5, 7)]:
        points = sum((y*y + y - x**3 - 2*x) % p == 0
                     for x, y in product(range(p), repeat=2))
        assert points + 1 == count
    for p in (7, 11):
        singular = [(x, y) for x, y in product(range(p), repeat=2)
                    if (y*y + y - x**3 - 2*x) % p == 0
                    and (2*y + 1) % p == (3*x*x + 2) % p == 0]
        assert len(singular) == 1 and (12*singular[0][0]) % p != 0


def characters():
    checked = 0
    for n, r in [(n, 4) for n in range(1, 21)] + [(n, 6) for n in range(1, 9)]:
        image, kernel = set(), []
        for vals in product(range(n), repeat=r - 1):
            last = sum((-1)**i * x for i, x in enumerate(vals)) % n
            y = tuple((x - last) % n for x in vals)
            image.add(y)
            if not any(y):
                kernel.append(vals)
            checked += 1
        assert set(kernel) == {(x,) * (r-1) for x in range(n)}
        assert len(image) == n**(r-2)
        assert len({tuple(2*x % n for x in a) for a in image}) == (n // gcd(n, 2))**(r-2)
    return checked


def lattice(bound):
    # Coordinates are v,w,F,G1,G2,G3,B1,B2,a1,a2 with the two
    # last roots projected off the hyperbolic plane spanned by v,w.
    mat = diag(Matrix([[0, 1], [1, -1]]), -2*eye(8))
    for i, j in [(2, 3), (2, 4), (2, 5), (3, 6), (4, 7), (8, 9)]:
        mat[i, j] = mat[j, i] = 1
    assert abs(mat[2:8, 2:8].det()) == mat[8:, 8:].det() == 3
    v, w, f, g1, g2, g3, b1, b2, a1, a2 = eye(10).columnspace()
    theta = 3*f + 2*(g1+g2+g3) + b1 + b2
    assert (theta.T*mat*theta)[0] == -2
    # Extend the index-three sublattice by either identification of
    # discriminant groups. Representatives have integral pairings.
    for sign in (-1, 1):
        glue = mat.inv()*(b1 + sign*a1)
        basis = eye(10)
        basis[:, 9] = glue
        gram = basis.T * mat * basis
        assert abs(gram.det()) == 1
        assert all(x.is_Integer for x in gram)
        assert all(gram[i, i] % 2 == 0 for i in range(2, 10))
        for n in range(1, bound + 1, 2):
            eps = 1 if n % 4 == 1 else -1
            t = ((eps*n - 1)//2)*theta
            T = eye(10) + (t*v.T - v*t.T - (t.T*mat*t)[0]/2*v*v.T)*mat
            U = T * diag(eps, eps, *([1]*8))
            A = basis.inv() * U * basis
            assert A.T * gram * A == gram
            assert all(x.is_Integer and x % 2 == 0 for x in A-eye(10))
            for z in [f, b1, b2]:
                assert U*z == z
            assert U*(n*v - theta) == v - theta
            assert all(q % 4 == 0 for q in U*((n-2)*v) + v)
            assert [s for s in (-1, 1) if (1+n*s - (3-n)) % 4 == 0] == [1]
            assert ((n*v-theta).T*mat*w)[0] == n
            assert ((n*v-a1-a2).T*mat*w)[0] % 2 == 1


def cubic_mod_two():
    # Test the FULL downstairs cubic for four branch points (genus one)
    # at n=1. The ten displayed classes upstairs have odd index three.
    # Basis of N as in lattice(); signs ordered P0..P3, F, B1..B3.
    mat = diag(Matrix([[0, 1], [1, -1]]), -2*eye(8))
    for i, j in [(2, 3), (2, 4), (2, 5), (3, 6), (4, 7), (8, 9)]:
        mat[i, j] = mat[j, i] = 1
    v, w, f, g1, g2, g3, b1, b2, a1, a2 = eye(10).columnspace()
    b3 = v - 3*f - 2*(g1+g2+g3) - b1 - b2
    roots = [a1, a2, v-a1-a2, f, b1, b2, b3]
    assert all(int(x) % 2 == 0 for x in sum(roots, 0*v))
    # No proper nonempty sub-sum vanishes mod 2.
    for mask in range(1, 127):
        z = sum((r for i, r in enumerate(roots) if mask >> i & 1), 0*v)
        assert any(int(x) % 2 for x in z)
    signs = [[4, 5, 6, 7], [3], [4], [], [], [], [5], [6],
             [2, 3, 4, 5, 6, 7], [1, 3, 4, 5, 6, 7]]
    # Each vector has coordinates A, N, exceptional.
    d = 43
    basis = []
    for i, pattern in enumerate(signs):
        basis.append([0]+[int(i == j) for j in range(10)]
                     + [int(t in pattern) for t in range(8)] * 4)
    for p in range(4):
        basis.append([1]+[0]*10+[int(t//8 == p) for t in range(32)])
    for i in [0]+[11+t for t in range(32) if t % 8]:
        basis.append([2*int(i == j) for j in range(d)])
    assert len(basis) == d
    # Sparse list of ordered entries of the symmetric cubic upstairs.
    table = []
    for i in range(10):
        for j in range(10):
            if mat[i, j]:
                term = (0, i+1, j+1)
                for _ in range(3):
                    table.append((*term, int(mat[i, j])))
                    term = term[1:]+term[:1]
    for t in range(32):
        e = 11+t
        table.append((e, e, e, 1 if t % 8 < 4 else 2))
        if t % 8 >= 4:
            for i, z in enumerate(-mat * [f, b1, b2, b3][t % 8 - 4]):
                if z:
                    table.extend([(i+1, e, e, int(z)), (e, i+1, e, int(z)),
                                  (e, e, i+1, int(z))])
    pivots = {}
    for i, x in enumerate(basis):
        for y in basis[i:]:
            linear = [0]*d
            for a, b, c, val in table:
                linear[c] += x[a]*y[b]*val
            row = 0
            for j, z in enumerate(basis):
                upper = sum(u*v for u, v in zip(linear, z))
                assert upper % 2 == 0
                row |= ((upper//2) % 2) << j
            while row:
                lead = row.bit_length()
                if lead not in pivots:
                    pivots[lead] = row
                    break
                row ^= pivots[lead]
    assert len(pivots) == d
    return d


if __name__ == "__main__":
    elliptic()
    print("Elliptic invariants, point counts and nodes checked.")
    print("Checked", characters(), "peripheral tuples.")
    print("Cubic polarization has full rank modulo 2 in genus one:", cubic_mod_two())
    lattice(255)
    print("Both lattice gluings and all 128 odd orders through 255 checked.")
