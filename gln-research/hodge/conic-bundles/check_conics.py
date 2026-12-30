"""Finite models and polynomial identities for conics.tex.

Run with Python 3 and SymPy. Neither the sheaf arguments nor the arithmetic
and geometric conclusions follow from these checks alone.
"""
from itertools import product
from sympy import Poly, expand, symbols


def degree_tests():
    # Denominator n. Each connected line scheme contributes a value a
    # satisfying 2a = total. On each split component one label is free.
    count = 0
    for n, r, s in product(range(1, 13), range(6), range(3)):
        classes = set()
        for total in range(n):
            allowed = [x for x in range(n) if (2*x - total) % n == 0]
            for a in product(allowed, repeat=r):
                for left in product(range(n), repeat=s):
                    # Pass to denominator 2n and remove half the total times H.
                    bits = tuple((2*x - total) % (2*n) for x in a)
                    assert all(x in (0, n) for x in bits)
                    for x in left:
                        y = (total - x) % n
                        residual = 2*x - total
                        assert (2*y - total + residual) % (2*n) == 0
                    classes.add(tuple(int(x != bits[0]) for x in bits[1:]))
                    count += 1
        expected = 2**max(0, r-1) if n % 2 == 0 else 1
        assert len(classes) == expected
    return count


def chern():
    z, v, w, m = symbols("z v w m")
    hypersurface = 2*z + m
    r1 = 3*z + v - hypersurface
    r2 = 3*z*z + 2*z*v + w - hypersurface*r1
    r3 = -hypersurface*r2

    def push(p):
        p = Poly(expand(p*hypersurface), z)
        assert p.degree() <= 4
        return expand(p.nth(2) - v*p.nth(3) + (v*v-w)*p.nth(4))

    delta = 3*m - 2*v
    assert expand(r2 - (z*z + m*z + w - m*v + m*m)) == 0
    assert push(r1) == 2
    assert expand(push(r2)-delta) == 0
    assert expand(push(r3)+delta**2) == 0


def characteristic_two():
    t, s, y, z, a = symbols("t s y z a")

    def norm(u, v):
        return u*u + u*v + v*v/t

    def zero(expr):
        assert Poly(expand(expr), t, s, y, z, a, modulus=2).is_zero

    zero(norm(1, t*(y+t*z)) - (1+t*(y*y+y)+t*t*(z+t*z*z)))
    zero(norm(s+t*z, t) - (s*s + (1+s)*t + t*t*(z*z+z)))
    # Place the double line in the first coordinate and check the tangent.
    e, h = symbols("e h")
    disc = (1+s)*t*t + y*e*e + z*h*h + t*e*h
    assert all(sum(exps) >= 3 for exps, c in Poly(disc-t*t, t, e, h, s, y, z).terms())


def contact(p, a, at_q):
    # Solve the two equations at infinity coefficient by coefficient.
    # On a branch the coefficient of order j appears with multiplier 1.
    v = [0]*7
    for j in range(1, 7):
        sq = sum(v[i]*v[j-2-i] for i in range(j-1))
        v[j] = (-v[j-1] - ((j == 2) + a*sq if at_q else a*(j == 2) + sq)) % p
    return v


def branches():
    count = 0
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31):
        for at_q in (True, False):
            jets = [contact(p, a, at_q) for a in range(p)]
            for a in range(p):
                for b in range(a):
                    first = next(j for j in range(7) if jets[a][j] != jets[b][j])
                    assert first == (6 if at_q else 2)
                    count += 1
    return count


if __name__ == "__main__":
    print("Multidegree assignments", degree_tests())
    print("Boundary contact comparisons", branches())
    chern()
    characteristic_two()
    print("Chern pushforwards, norm identities and double-line tangent passed")
