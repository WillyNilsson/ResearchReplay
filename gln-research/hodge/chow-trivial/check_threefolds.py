"""Finite arithmetic and linear checks for threefolds.tex. Run with Python 3."""
from fractions import Fraction
from math import prod
from sympy import cancel, factorint, primerange, symbols


def quotient():
    x, a, b = symbols("x a b")
    v2 = x * (x + a) * (x + b)
    u = v2 / x**2
    w2 = v2 * (1 - a * b / x**2) ** 2
    assert cancel(w2 - u**3 + 2 * (a + b) * u**2 - (a - b)**2 * u) == 0
    dual = []
    for a, b, x, v, r, s, shift, sign in [
        (4, 64, 16, 160, 36, 100, 0, 1),
        (1, 81, 9, 90, 64, 100, 25, -1),
    ]:
        assert max(factorint(2 * a * b * (a - b))) <= 5
        assert v**2 == x * (x + a) * (x + b)
        m = Fraction(3 * x**2 + 2 * (a + b) * x + a * b, 2 * v)
        xx = m**2 - a - b - 2 * x
        assert (xx, m * (x - xx) - v) == (0, 0)
        assert r + s == 2 * (a + b) and r * s == (a - b)**2
        assert {shift + sign * Fraction(t, 4) for t in (0, r, s)} == {0, 9, 25}
        dual.append(shift)
    assert dual == [0, 25]


def cuts(a, primes):
    n = len(a)
    for i, p in enumerate(primes, 1):
        assert p > 5 and a[0] % p == a[i] % p
        assert len({x % p for x in a}) == n - 1
    # Subsets modulo complement have a unique representative avoiding vertex 0.
    # A cut must separate the endpoints of some edge with a single collision.
    count = 0
    for mask in range(2, 1 << n, 2):
        hit = [i for i in range(1, n) if (mask >> i) & 1]
        assert any(sum(a[j] % p == 0 for j in hit) == 1 for p in primes)
        count += 1
    return count


def characters(r):
    # A peripheral tuple has zero sum. Restrict to products gamma_0 gamma_i.
    # The all-ones vector should be the whole kernel.
    image = set()
    kernel = []
    for x in range(1 << r):
        if bin(x).count("1") % 2:
            continue
        y = (x ^ ((x & 1) * ((1 << r) - 1))) >> 1
        image.add(y)
        if not y:
            kernel.append(x)
    assert kernel == [0, (1 << r) - 1]
    assert len(image) == 2**(r - 2)


def main():
    quotient()
    assert cuts([0, 7, 11], [7, 11]) == 3
    total = 0
    for g in range(1, 9):
        primes = list(primerange(2 * g + 7, 200))[:2*g]
        m = prod(primes)
        a = [0]
        for j, p in enumerate(primes, 1):
            t = m // p
            a.append((j - j * t * pow(t, -1, p)) % m)
        total += cuts(a, primes)
        characters(2 * g + 2)
    print("Both halves, good reductions, isogeny formula and kernel points verified.")
    print("The explicit three cuts and", total, "CRT cuts verified.")
    print("Peripheral character maps checked for genera 1 through 8.")


if __name__ == "__main__":
    main()
