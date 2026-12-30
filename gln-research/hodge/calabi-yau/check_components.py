"""Exact sample calculations for Sections 7 and 9. Python 3.10+."""

from fractions import Fraction
from itertools import product
from math import gcd


def d(x, y):
    return x*x - x*y + y*y


def val2(a):
    assert a > 0
    return (a & -a).bit_length() - 1


def cubic():
    vals = set()
    for x, y in product(range(-40, 41), repeat=2):
        a = d(x, y)
        assert a % 3 in (0, 1)
        if a:
            assert val2(a) % 2 == 0
        vals.add(a)

    def uu(u, v):
        return u[0]*v[1] + u[1]*v[0] + u[2]*v[3] + u[3]*v[2]

    checks = 0
    for s in range(1, 17):
        b = 6*s*s
        e, f = (1, -b, 0, 0), (0, b, 1, -b)
        assert (uu(e, e), uu(e, f), uu(f, f)) == (-2*b, b, -2*b)
        assert e[0]*f[2] - e[2]*f[0] == 1
        for a in vals:
            assert b*a-1 not in vals  # root
            assert not a or b*a not in vals  # nonzero null vector
            checks += len(vals)
    print("Cubic examples:", len(vals), "distinct binary values,", checks,
          "value pairs at 16 scales.")


def mul(a, b):
    return tuple(tuple(sum(u*v for u, v in zip(row, col))
                       for col in zip(*b)) for row in a)


def transpose(a):
    return tuple(zip(*a))


def diag(*xs):
    return tuple(tuple(x if i == j else 0 for j in range(len(xs)))
                 for i, x in enumerate(xs))


def power(a, k):
    out = diag(*([1]*len(a)))
    while k:
        if k % 2:
            out = mul(out, a)
        a = mul(a, a)
        k //= 2
    return out


def root_axes():
    """K and R both have Gram diag(2,-4). A root is (1,1,0,0)."""
    form = diag(2, -4, 2, -4)
    v = (7, 1, 0, 0)
    ell = (2, 7, 0, 0)
    prime = 47
    assert (2*v[0]**2 - 4*v[1]**2) % prime == 0
    assert gcd(v[0], prime) == 1

    # h, its primitive perpendicular j in R, reduced plane diag(a,-b),
    # and a positive solution (r,t) to r^2 - ab t^2 = 1.
    for h, j, a, b, r, t in (
            ((0, 0, 1, 0), (0, 0, 0, 1), 1, 94, 2143295, 221064),
            ((0, 0, 4, 1), (0, 0, 1, 2), 7, 47, 2376415, 131016)):
        rows = (v, j, h, ell)
        gram = mul(mul(rows, form), transpose(rows))
        q0, q1, q2, q3 = [gram[i][i] for i in range(4)]
        assert gram == diag(94, q1, q2, -188)
        assert q2*b == -q3*a and q1 < 0 and q2 > 0
        assert val2(a*b) % 2 or (a*b) % 7 == 0 and (a*b) % 49 != 0

        # Orthogonal projection to Q j has square u^2 / q1,
        # with u running through the multiples of the divisibility of j.
        div = gcd(2*j[2], 4*j[3])
        cs = []
        u = 0
        while u*u <= -2*q1:
            c = -2 - Fraction(u*u, q1)
            assert c < 0
            cs.append(c)
            assert c.denominator % prime
            for z in range(prime):
                assert (c.numerator - c.denominator*q2*z*z) % prime
            u += div

        assert r*r-a*b*t*t == 1
        trans = ((1, 0, 0, 0), (0, 1, 0, 0),
                 (0, 0, r, b*t), (0, 0, a*t, r))
        assert mul(mul(transpose(trans), gram), trans) == gram
        # Find a power preserving the original lattice, not just this basis.
        inverse = mul(mul(diag(*(Fraction(1, q) for q in (q0, q1, q2, q3))),
                          rows), form)
        assert mul(inverse, transpose(rows)) == diag(1, 1, 1, 1)
        for k in range(1, 500):
            g = mul(mul(transpose(rows), power(trans, k)), inverse)
            if all(x.denominator == 1 for row in g for x in row):
                assert mul(mul(transpose(g), form), g) == form
                break
        else:
            raise AssertionError("No integral power in sample range")
        print("Axis", h[2:], "excluded c =", ", ".join(map(str, cs)),
              "and integral power", k)


if __name__ == "__main__":
    cubic()
    root_axes()
