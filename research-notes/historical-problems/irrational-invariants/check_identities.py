"""Finite checks for the two norm construction. Requires Python 3 and SymPy.

The sieve estimates and the height inequality are separate mathematical inputs.
"""
from math import gcd, isqrt
import sympy as sp

m, j = sp.symbols("m j")
c = 1728
a = m**4 + 96*m
s = m**3 + 72
t = sp.cancel((a**3 + c**2 - s**4) / c)
D = 256*(m**3 + 108)*(m**6 + 160*m**3 + 6912)
assert sp.expand(t + 2*m**6 + 352*m**3 + 13824) == 0
assert sp.expand(t*t - 4*a**3 - D) == 0
assert abs(sp.resultant(a, s**4 - c**2, m)) == 2**60 * 3**18
assert abs(sp.resultant(s, a**3 - c**2, m)) == 2**42 * 3**15
assert sp.gcd(m**3 + 108, m**6 + 160*m**3 + 6912) == 1

# Invariants of y^2 + xy = x^3 + (36/j)x - 1/j + 3456/j^2.
b2, b4, b6 = 1, 72/j, -4/j + 13824/j**2
c4 = b2*b2 - 24*b4
c6 = -b2**3 + 36*b2*b4 - 216*b6
delta = sp.cancel((c4**3 - c6**2)/c)
assert sp.cancel(c4 - (1 - c/j)) == 0
assert sp.cancel(c6 + (1 - c/j)**2) == 0
assert sp.cancel(delta - (1 - c/j)**3/j) == 0

def test_family(n):
    A, S = n**4 + 96*n, n**3 + 72
    T = -2*n**6 - 352*n**3 - 13824
    assert gcd(A*S, 6) == 1 and c*T == A**3 + c*c - S**4
    assert gcd(A, S**4 - c*c) == gcd(S, A**3 - c*c) == 1
    d = T*T - 4*A**3
    if n <= -5:
        assert d < 0
    return d

tested = [n for n in range(-12000, 12001) if gcd(n, 6) == 1]
for n in tested:
    test_family(n)
assert test_family(-5) == -172516 * 8**2
assert test_family(1) == 770957 * 16**2

# Check the sixteen congruence choices in the thin interval exactly.
residues = [b for b in range(c) if b*b % c == 1]
assert len(residues) == 8
passed = 0
for A in range(c+1, 10001*c + 1, c):
    z = isqrt(A**3)
    if z*z == A**3:
        continue
    choices = [z-c + 1 + (r - (z-c+1)) % c + off
               for r in residues for off in (0, c)]
    assert len(set(choices)) == 16
    for b in choices:
        T, rem = divmod(A**3 + c*c - b*b, c)
        assert not rem and T*T < 4*A**3
        assert c*c*(T*T-4*A**3) == (A**3-(b-c)**2)*(A**3-(b+c)**2)
    passed += 1

print("Symbolic identities passed.")
print("Polynomial parameters tested:", len(tested))
print("Nonsquare strip parameters tested:", passed, "with 16 choices each.")
