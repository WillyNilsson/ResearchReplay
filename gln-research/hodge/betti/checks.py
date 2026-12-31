"""Exact finite illustrations for the kernel factorization and examples.

These checks do not certify quasi-isomorphisms, homotopy descent or any
infinite-dimensional calculation. They use only Python's standard library.
"""
from fractions import Fraction as Q
from itertools import product
from random import Random

rng = Random(31)

def matrix(rows, cols):
    return [[Q(rng.randrange(-7, 8), rng.randrange(1, 7)) for _ in range(cols)]
            for _ in range(rows)]

def mm(a, b):
    assert len(a[0]) == len(b)
    return [[sum(x*y for x,y in zip(row, col)) for col in zip(*b)]
            for row in a]

def scale(a, c):
    return [[x*c for x in row] for row in a]

def join(a):
    return [sum(r, []) for r in zip(*a)]

def powers(point, exponents):
    acc = Q(1)
    for x, n in zip(point, exponents):
        acc *= x**n
    return acc

def expansion(a, pt, b):
    m = len(b)
    return [[sum(powers(pt, k)*a[k][i][j] for k in a)
             for j in range(m)] for i in range(m)]

for d in range(1,4):
    for m in (2,3):
        identity = [[int(i == j) for j in range(m)] for i in range(m)]
        coeff = {k: matrix(m,m) for k in product(range(4), repeat=d)}
        t = matrix(m,m)
        r = Q(3,5)
        pt = [Q(1, 4+i) for i in range(d)]
        a = expansion(coeff, pt, identity)
        row = join([scale(identity, powers(pt,k)/r**sum(k)) for k in coeff])
        col = sum([scale(mm(t, coeff[k]), r**sum(k)) for k in coeff], [])
        assert mm(row, col) == mm(t,a)
        f = join([scale(coeff[k], r**sum(k)) for k in coeff])
        g = sum([scale(identity, powers(pt,k)/r**sum(k)) for k in coeff], [])
        assert mm(f,g) == a

# Product cell structure of two bouquets of two circles.
cells = [1,2]
prod_cells = [sum(a*b for i,a in enumerate(cells)
                  for j,b in enumerate(cells) if i+j == n) for n in range(3)]
assert prod_cells == [1,4,4]
assert (sum(prod_cells[::2]), sum(prod_cells[1::2])) == (5,4)

# Integer cellular coboundaries for RP^3, one cell per degree.
delta = [1 + (-1)**(n+1) for n in range(3)] + [0]
assert all(a*b == 0 for a,b in zip(delta, delta[1:]))
cohomology = [('Z' if not delta[n-1] else f'Z/{delta[n-1]}')
              if delta[n] == 0 else '0' for n in range(4)]
assert cohomology == ['Z','0','Z/2','Z']
print("Six exact polynomial factorizations passed in both orders.")
print("Product cell ranks:", prod_cells, "  RP^3 integral cohomology:", cohomology)
