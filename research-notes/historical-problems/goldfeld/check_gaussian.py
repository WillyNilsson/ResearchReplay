"""Exact finite checks for the example over Q(i). Python standard library."""
from collections import Counter
from fractions import Fraction
from itertools import product

if not __debug__:
    raise SystemExit("Run without -O so assertions are enabled.")


def count_prime(p):
    # y^2 + x y + y = x^3 + x^2 + 1
    return 1 + sum((y*y + x*y + y - x**3 - x*x - 1) % p == 0
                   for x, y in product(range(p), repeat=2))


def add(xy, uv):
    # Exact long Weierstrass addition, O represented by None.
    if xy is None:
        return uv
    if uv is None:
        return xy
    x, y = xy
    u, v = uv
    if x == u:
        if y + v + x + 1 == 0:
            return None
        slope = Fraction(3*x*x + 2*x - y, 2*y+x+1)
    else:
        slope = Fraction(v-y, u-x)
    intercept = y - slope*x
    z = slope*slope + slope - 1 - x - u
    return z, -((slope+1)*z + intercept + 1)


def multiply(a, b):
    x, y = a
    u, v = b
    return x*u-y*v, x*v+y*u


def valuation(a):
    x, y = a
    if x == y == 0:
        return 100
    n = 0
    while (x-y) % 2 == 0:
        x, y = (x+y)//2, (y-x)//2
        n += 1
    return n


def local_count(j):
    # O/(1+i)^j. Enumerate via (1+i)-adic binary digits.
    residues = [(0, 0)]
    place = (1, 0)
    for _ in range(j):
        a, b = place
        residues += [(x+a, y+b) for x, y in residues]
        place = multiply(place, (1, 1))
    units = [u for u in residues if valuation(u) == 0]
    squares = []
    for u in units:
        c, d = multiply(u, u)
        if all(valuation((c-x, d-y)) < j for x, y in squares):
            squares.append((c, d))
    assert len(units) == 2**(j-1)
    return 2*len(units)//len(squares)


def odd(p, q):
    # Both local signs equal +1 exactly at the trivial character.
    return p*q + (1-p)*(1-q)


def main():
    b2, b4, b6, b8 = 5, 1, 5, 6
    c4 = b2*b2-24*b4
    c6 = -b2**3 + 36*b2*b4 - 216*b6
    disc = -b2*b2*b8 - 8*b4**3 - 27*b6*b6 + 9*b2*b4*b6
    assert (c4, c6, disc) == (1, -1025, -608)
    assert -c6 % 8 == 1 and pow(-c6, 9, 19) == 18
    assert pow(-1, 9, 19) == 18
    x, a, b = -3, 1, 4
    assert a*a - b*b + (x+1)*a == x**3 + x*x + 1
    assert (2*a+x+1)*b == 0
    assert [count_prime(p) for p in (13, 29)] == [15, 35]
    group = [None]
    for _ in range(5):
        group.append(add(group[-1], (-1, 1)))
    assert group == [None, (-1, 1), (1, -3), (1, 1), (-1, -1), None]
    numbers = Counter({0: 2})
    for j in range(1, 6):
        numbers[j] = local_count(j) - sum(numbers.values())
    assert {k: v for k, v in numbers.items() if v} == {0: 2, 2: 2, 4: 4, 5: 8}
    mass = sum(Fraction(c, 2**e) for e, c in numbers.items())
    assert mass == 3
    q = Fraction(361, 724)
    assert odd(1/mass, q) == Fraction(1087, 2172)
    assert odd(Fraction(1, 12), q) == Fraction(2177, 4344)
    assert odd(Fraction(1, 16), Fraction(1, 4)) == Fraction(23, 32)
    print("Point, torsion bounds, local coefficients and three parity fractions passed.")


if __name__ == "__main__":
    main()
