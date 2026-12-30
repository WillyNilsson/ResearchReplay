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


if __name__ == "__main__":
    elliptic()
    print("Elliptic invariants, point counts and nodes checked.")
    print("Checked", characters(), "peripheral tuples.")
    lattice(255)
    print("Both lattice gluings and all 128 odd orders through 255 checked.")
