"""Finite exact checks for local-global.tex. Run with Python 3 and SymPy."""
from itertools import combinations, product
from sympy import Matrix, symbols, expand

# Six-plane configuration. Every four plane equations are independent.
A = [(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0)]
B = [(0, 1, 2, 1), (2, 0, 1, 1), (1, 2, 0, 1)]
assert all(Matrix(four).det() for four in combinations(A+B, 4))
def rotate(h):
    x, y, z, w = h
    return z, x, y, w
assert all(rotate(G[i]) == G[(i+1) % 3] for G in [A, B] for i in range(3))
assignments = []
for labels in product(range(3), repeat=3):
    if all(Matrix([A[i], B[labels[i]], A[j], B[labels[j]]]).det() == 0
           for i, j in combinations(range(3), 2)):
        assignments.append(labels)
assert assignments == [(i, i, i) for i in range(3)]

# The two-by-three system has no projective rank drop.
a, b, x, q, v = symbols("a b x q v")
T = Matrix([[a, b, 0], [0, a, b]])
assert [T[:, list(p)].det() for p in combinations(range(3), 2)] == [a*a, a*b, b*b]

# Poincare polynomials after removing the curve factor.
total = (1+v+v**2+v**3)*(1+v+v**2) + (v+v**2)*(1+v)**2
full = (1+v+v**2)**2*(1+v)
assert expand(total-full) == v**2+v**3
# Lines convention, x = xi. Pushforward kills x^0, x^1, x^2.
polynomial = expand((x+q)**4)
assert expand(polynomial.coeff(x, 3) - 3*q*polynomial.coeff(x, 4)) == q
# In an oriented symplectic basis take the mixed class e0 e3 - e1 e2.
def wedge(indices):
    indices = list(map(int, indices))
    if sorted(indices) != list(range(4)):
        return 0
    return (-1)**sum(i > j for i, j in combinations(indices, 2))
pairing = Matrix(2, 2, lambda i, j: wedge([0,3,i,j+2])-wedge([1,2,i,j+2]))
assert abs(pairing.det()) == 1
print("15 plane minors, 27 line assignments, rank minors, two polynomials and a perfect pairing")

# Forbidden products in the ranges used by the paper.
hidden = []
triples = 0
for r in range(1, 21):
    for i, j, l in product(range(2*r+1), repeat=3):
        e = 2*r-i-j-l
        if e <= 0:
            continue
        triples += 1
        if r <= 3:
            assert min(i,j,l) <= e
        if r == 1:
            assert min(i,j,l) < e
        if r == 2:
            k = 4-l
            assert max(0,2-i) + max(0,2-j) + max(0,k-2) >= 2+e
        if r == 4 and 2 <= min(i,j,l) and max(i,j,l) <= 6 and e == 1:
            hidden.append((i,j,8-l))
assert sorted(hidden) == [(2,2,5),(2,3,6),(3,2,6)]
print(triples, "forbidden triples through relative dimension 20")
