"""Exact enumeration by accumulated walk states for the Hill note.

A state consists of the numbers of negative and positive steps taken.
Paths hitting either endpoint in the interior are discarded. Nothing
from the spectral calculation enters the enumeration.
"""
from fractions import Fraction as F
from math import factorial


def walk_sum(n, negatives):
    """Return signed weight and derivative at z=0 with denominators n^2-j^2+z."""
    assert (n+negatives) % 2 == 0
    positives = (n+negatives)//2
    table = {(0, 0): (F(1), F(0))}
    for a in range(negatives+1):
        for b in range(positives+1):
            if a+b == 0:
                continue
            j = -n-2*a+4*b
            interior = (a, b) != (negatives, positives)
            if interior and abs(j) == n:
                continue
            value, derivative = F(0), F(0)
            for cell in ((a-1, b), (a, b-1)):
                if cell in table:
                    v, d = table[cell]
                    value += v
                    derivative += d
            if interior:
                denominator = n*n-j*j
                value /= denominator
                derivative = (derivative-value)/denominator
            table[(a, b)] = value, derivative
    return table[(negatives, positives)]


def main():
    for m in range(1, 121):
        n = 2*m+1
        b1, d1 = walk_sum(n, 1)
        b3, _ = walk_sum(n, 3)
        assert b1 == 0
        assert d1 == -F(m+2, 32*4**m*m*(m+1)**2*factorial(2*m))
        expected = F(3*(m+2), 256*4**m*m*(m+1)**2*factorial(2*m) *
                     (n*n-1)*(n*n-4))
        if m == 1:
            assert b3 == F(1, 2949120)
        else:
            assert b3 == expected
            assert b3 == -d1*F(3, 8*(n*n-1)*(n*n-4))
        if m <= 5:
            print("B3(%d) =" % n, b3)
    print("B1, B1 derivative and B3 pass exactly through m = 120.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so that all assertions are active.")
    main()
