"""Rational Bernstein certificate for the numerical lemma in extremal.tex.

Run with Python 3.9 or later. No third-party packages are needed.
The three formal variables are x, y, z. Unused variables have degree zero.
"""
from fractions import Fraction as Q
from itertools import product
from math import comb, lcm

class Polynomial:
    def __init__(self, value):
        if isinstance(value, Polynomial):
            self.terms = value.terms
        elif isinstance(value, dict):
            self.terms = {key: c for key, c in value.items() if c}
        else:
            self.terms = {(0, 0, 0): Q(value)} if value else {}

    def __add__(self, other):
        values = self.terms.copy()
        for key, c in Polynomial(other).terms.items():
            values[key] = values.get(key, 0) + c
        return Polynomial(values)

    __radd__ = __add__

    def __neg__(self):
        return Polynomial({key: -c for key, c in self.terms.items()})

    def __sub__(self, other):
        return self + (-Polynomial(other))

    def __rsub__(self, other):
        return other + (-self)

    def __mul__(self, other):
        values = {}
        for (i, j, k), c in self.terms.items():
            for (p, q, r), d in Polynomial(other).terms.items():
                key = (i+p, j+q, k+r)
                values[key] = values.get(key, 0) + c*d
        return Polynomial(values)

    __rmul__ = __mul__

    def __truediv__(self, scalar):
        return self * (Q(1)/scalar)

    def __pow__(self, n):
        value = Polynomial(1)
        for _ in range(n):
            value = value*self
        return value

x = Polynomial({(1, 0, 0): Q(1)})
y = Polynomial({(0, 1, 0): Q(1)})
z = Polynomial({(0, 0, 1): Q(1)})

def rectangle(w, b):
    W, s = w*x, b*y
    bound = Q(11,28) - Q(7071,20000)*s**3*sum(
        Q(comb(2*j, j), (2*j+3)*4**j)*(s**2/2)**j for j in range(7))
    return 1-4*W*((1-W)**2+bound*(2*W*(1-W)+W**2*s))

def cube(r, region):
    t = x/4 if region in (1, 2) else Q(1,4)+x/20
    s, c = 1-t, t*z
    if region == 1:
        d = t*y
    elif region == 2:
        d = t+(s-2*c-t)*y
    else:
        d = (s-2*c)*y
    alpha, beta = (s+d)/2, (s-d)/2
    k = 1-2*(alpha**2+beta**2+c**2)
    J = (1+k)/4 - k**2/8 + k**3/24
    return (s*(2*s-1)*((1+r)**3-4*r**2-4*(2*r+s)*J)
            +4*(beta-c)*(s-2*r)*((2*s-1)*(J+alpha**2)-alpha*s**2))

def transform(array, degrees, axis, matrix):
    # Apply the same matrix to every line in one direction.
    n = degrees[axis]
    ranges = [range(d+1) if i != axis else (0,) for i, d in enumerate(degrees)]
    output = {}
    for key in product(*ranges):
        ids = [key[:axis]+(j,)+key[axis+1:] for j in range(n+1)]
        line = [array.get(k, 0) for k in ids]
        for k, row in zip(ids, matrix):
            output[k] = sum(v*w for v,w in zip(line,row))
    return output

def bernstein(polynomial):
    degrees = tuple(max(k[i] for k in polynomial.terms) for i in range(3))
    common = lcm(*(c.denominator for c in polynomial.terms.values()))
    array = {key: c.numerator*(common//c.denominator)
             for key, c in polynomial.terms.items()}
    for axis, n in enumerate(degrees):
        scale = lcm(*(comb(n, j) for j in range(n+1)))
        matrix = [[comb(k, j)*(scale//comb(n, j))
                   for j in range(n+1)] for k in range(n+1)]
        array = transform(array, degrees, axis, matrix)
    return degrees, array

def verify(label, polynomial, expected_degrees, subdivisions):
    degrees, array = bernstein(polynomial)
    if degrees != expected_degrees:
        raise ArithmeticError((label, degrees, expected_degrees))
    boxes = [array]
    for axis, count in enumerate(subdivisions):
        n = degrees[axis]
        left = [[comb(k,j)*2**(n-k) for j in range(n+1)] for k in range(n+1)]
        right = [row[::-1] for row in left[::-1]]
        for _ in range(count):
            boxes = [transform(A, degrees, axis, M)
                     for A in boxes for M in (left, right)]
    count = sum(len(A) for A in boxes)
    negatives = sum(v < 0 for A in boxes for v in A.values())
    zeros = sum(v == 0 for A in boxes for v in A.values())
    print(label, 'degrees', degrees, 'boxes', len(boxes),
          'entries', count, 'negative', negatives, 'zero', zeros)
    if negatives:
        raise ArithmeticError(label)
    if zeros:
        if label not in ('P1 region 1 r 0','P1 region 2 r 0'):
            raise ArithmeticError((label, 'expected positivity'))
        if min(v for A in boxes for k,v in A.items() if k[0] == 9) <= 0:
            raise ArithmeticError((label, 'expected positivity on last x face'))
        print('  all entries with x-index 9 are positive')
    return boxes

if __name__ == '__main__':
    for w, b in ((Q(17,20),1), (1,Q(7,10))):
        verify(f'P0 {w} {b}', rectangle(w,b), (3,16,0), (5,4,0))
    for region in (1,2,3):
        for r in (Q(0), Q(3,17)):
            verify(f'P1 region {region} r {r}', cube(r,region), (9,7,7), (0,0,0))
