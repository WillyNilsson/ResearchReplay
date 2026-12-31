"""Finite integer checks of the duplication argument in Section 6.

Only the proof in the paper establishes the infinite sequence and its bounds.
"""
from math import gcd


def verify(x, steps):
    f = x**3 - x
    # Rational twist and point from the text.
    assert (f*f)**2 == (f*x)**3 - f*f*(f*x)
    a, b = x, 1
    for j in range(steps):
        c = (a*a + b*b)**2
        d = 4*a*b*(a*a - b*b)
        assert c-d == (a*a - 2*a*b - b*b)**2
        assert gcd(c, d) == 1 and (c+d) % 2 == 1
        assert c > d > 0 and 4*c*b >= a*d
        assert 4**(j+1)*c >= x*d
        a, b = c, d
    assert 3*x >= 2*(x+2)  # 1/(x+2) >= 2/(3x)


if __name__ == "__main__":
    for n in range(4, 516, 2):
        verify(n, 5)
    print("Verified 256 twists with 5 duplications each.")
