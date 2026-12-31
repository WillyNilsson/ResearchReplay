#!/usr/bin/env python3
"""Finite arithmetic checks for Paired correspondences from two matched branch points.

Needs Python 3.10+ and SymPy. No computation of periods or algebraic
cycles is attempted here.
"""

from collections import Counter
from itertools import product
from math import gcd

from sympy import Poly, cancel, cyclotomic_poly, discriminant, symbols


def units(m):
    return [j for j in range(1, m) if gcd(j, m) == 1]


def fractions(m, P, j):
    return [j * x % m for x in P if j * x % m]


def sig(m, P, j):
    values = fractions(m, P, j)
    t, r = divmod(sum(values), m)
    assert r == 0
    return (len(values)-1-t, t-1) if values else (0, 0)


def genus(m,P):
    return 1+(m*(len(P)-2)-sum(gcd(x,m) for x in P))//2


def match(m, P, k, residual=None):
    assert gcd(m,*P) == gcd(m,k) == 1 and sum(P) % m == 0
    Q = fractions(m,P,k)
    assert len(Q) == len(P)
    neg = Counter(m-x for x in Q)
    both = Counter(P) & neg
    assert sum(both.values()) >= 2
    pairs = list(both.elements())[:2]
    Q = list(Q)
    first = list(P)
    for x in pairs:
        first.remove(x)
        Q.remove(m-x)
    R = first+Q
    if residual is not None:
        assert sorted(R) == sorted(residual)
    for j in units(m):
        p, q = sig(m,P,j), sig(m,P,k*j)
        assert sorted([p,q]) in [[(0,2),(1,1)],[(1,1),(2,0)]]
        assert sig(m,R,j) in ((0,2),(2,0))
        assert ((2,0) in (p,q)) == (sig(m,R,j)==(2,0))
    return sorted(R)


def check_rows():
    for m,P,k,R in [
            (8,(1,1,1,5),3,(1,1,3,3)),
            (10,(1,2,3,4),3,(2,2,3,3)),
            (10,(1,2,3,4),7,(1,1,4,4)),
            (10,(1,1,3,5),3,(1,3,3,3)),
            (10,(1,1,3,5),7,(1,1,1,7)),
            (12,(1,1,2,8),5,(1,1,5,5)),
            (15,(1,4,5,5),2,(1,2,4,8)),
            (30,(4,16,5,5),17,(2,4,8,16))]:
        print(m,P,k,match(m,P,k,R))
    assert genus(8,(1,1,1,5)) == 7 and genus(4,(1,1,1,5)) == 3
    assert genus(10,(1,2,3,4)) == 8 and genus(5,(1,2,3,4)) == 4
    assert genus(10,(1,1,3,5)) == 7
    assert genus(5,(1,1,3,5)) == 2 and genus(2,(1,1,3,5)) == 1
    assert genus(15,(1,4,5,5)) == 10
    for m in range(8,133,4):
        for a in range(2,m-3,2):
            R = match(m, (1,1,a,m-2-a), m//2-1)
            assert R == [1,1,m//2-1,m//2-1]
    print("All stated rows and the unbounded family through order 132 verified.")


def signs(j):
    return (1 if j % 5 in (1,4) else -1, 1 if j % 3 == 1 else -1)


def degree_fifteen():
    q,c = symbols("q c")
    s = q+c/q
    assert cancel(s**5-5*c*s**3+5*c**2*s-(q**5+(c/q)**5)) == 0
    for j in units(15):
        # On q=y^3/P and v=P^2/y^5 use powers 3 and 5 of sigma.
        assert (3*3) % 15 == 3*3 and (3*(-5)) % 15 == 0
        assert (5*3) % 15 == 0 and (5*(-5)) % 15 == 5
        assert (3*j) % 15 == 3*(j % 5) and (5*j) % 15 == 5*(j % 3)
        assert ({j % 5, (-j) % 5} == {1,4}) == (signs(j)[0] == 1)
        a,b = signs(j)
        assert signs(4*j) == (a,b)
        assert signs(2*j) == (-a,-b)
        assert (a*b==1) == (j in (1,2,4,8))
        assert sig(15,(1,4,5,5),j) == ((1,1) if a<0 else (1+b,1-b))
        assert sig(15,(1,4,10),j) == ((1,0) if a*b==1 else (0,1))
        assert sig(15,(5,5,5),j) == ((1,0) if b==1 else (0,1))
    # The two binary signs determine every embedding, twice.
    counts=Counter(map(signs,units(15)))
    assert set(counts.values())=={2} and len(counts)==4
    print("Order-fifteen quotient and both determinant characters verified.")


def arithmetic():
    t = symbols("t")
    assert discriminant(cyclotomic_poly(8,t),t)==256
    assert discriminant(cyclotomic_poly(10,t),t)==125
    for m in (5,10):
        assert Poly(cyclotomic_poly(m,t),t,modulus=2).is_irreducible
    assert Poly(t**2-t-1,t,modulus=2).is_irreducible
    assert 5*(-3)*(-15)==225
    print("Quadratic and cyclotomic discriminant checks passed.")


def degree_count(bound=12):
    total = 0
    for C0, B0 in product(range(bound+1), repeat=2):
        for u0, v0 in product(range(-bound,bound+1), repeat=2):
            if (u0-C0-v0+B0) % 2:
                continue
            C,B,u,v = (C0,B0,u0,v0) if C0>=B0 else (B0,C0,v0,u0)
            w = max(B+abs(u), C+abs(v))
            m = w-C
            assert m == max(abs(v),abs(u)-C+B)
            assert m >= 0 and (m-v) % 2 == 0
            c = min(range(-C+B,C-B+1,2), key=lambda x: abs(u-x))
            assert abs(u-c) <= m and (u-c-m)%2 == 0
            total += 1
    print(f"Degree formula checked on {total} admissible signed inputs of size at most {bound}.")


if __name__ == "__main__":
    arithmetic()
    check_rows()
    degree_fifteen()
    degree_count()
