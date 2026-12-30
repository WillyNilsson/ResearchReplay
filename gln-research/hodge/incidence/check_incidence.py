"""Exact finite checks for Integral incidence and canonical polarizations.

Run with Python 3.9+ (standard library). The finite groups in the first
test are abstract modules, with no model of a nonreduced group scheme.
The other tests use integer matrices, not geometric realizability.
"""
from itertools import product
from math import gcd, lcm

def image(matrix, n):
    a,b,c,d = matrix
    return {((a*i+b*j) % n, (c*i+d*j) % n)
            for i,j in product(range(n),repeat=2)}

def check_radicals():
    count = 0
    for n in range(2, 8):
        for a,b,c,d in product(range(n), repeat=4):
            h = image((a,b,c,d), n)
            ht = image((a,c,b,d), n)
            for t in range(1,n+1):
                if n % t == 0:
                    def torsion(k):
                        return sum((t*i)%n == (t*j)%n == 0 for i,j in k)
                    assert torsion(h) == torsion(ht)
            ann = {(x,y) for x,y in product(range(n),repeat=2)
                   if all((x*i+y*j)%n == 0 for i,j in h)}
            assert n*n == len(h)*len(ann)
            assert all((a*x+c*y)%n == (b*x+d*y)%n == 0 for x,y in ann)
            count += 1
    return count

def exponent(a,b,c,d):
    return abs(a*d-b*c)//gcd(a,b,c,d)

def check_degrees():
    # The columns of M are the allowed family lattice. The exponent of a
    # rank-two quotient equals determinant / gcd of all entries.
    count = 0
    extremes = set()
    for u,v,r,s in product(range(1,13), repeat=4):
        for t in range(u):
            a = exponent(u,t,0,v)
            b = lcm(r,s)
            c = exponent(r*u,r*t,0,s*v)
            assert c % lcm(a,b) == a*b % c == 0
            # c lambda^{-1} factors through M.
            assert c%r == c%s == 0
            assert c%(r*u) == c%(s*v) == (t*c)%(s*v*u) == 0
            if a == b == 6:
                extremes.add(c)
            count += 1
    assert {6,36}.issubset(extremes)
    return count

def curve(u,v):
    return u[0]*v[1]-u[1]*v[0]

def form(z,t):
    x,y,e = z
    X,Y,E = t
    return curve(x,Y)+curve(y,X)-curve(e,E)

def scale(s,x):
    return tuple(s*i for i in x)

def add(*xs):
    return tuple(map(sum,zip(*xs)))

def check_sign():
    count = 0
    # H^3 = two isotropic planes and one negative exceptional plane.
    # M(u)=(a u, b u, c u) has Gram coefficient 2ab-c^2.
    for a,b,c in product(range(1,6),range(1,6),range(-5,6)):
        q = 2*a*b-c*c
        if q <= 0:
            continue
        def M(u):
            return scale(a,u),scale(b,u),scale(c,u)
        def primitive(y,e):
            return add(scale(c,e),scale(-a,y)),scale(b,y),scale(b,e)
        vectors = [primitive(v[:2],v[2:]) for v in
                   [(1,0,0,0),(0,1,0,0),(0,0,1,0),(0,0,0,1),(3,-1,4,2)]]
        for z,t in product(vectors,repeat=2):
            assert form(z,M((1,0))) == form(z,M((0,1))) == 0
            def exceptional(z):
                return add(scale(b,z[2]),scale(-c,z[1]))
            assert -b*b*form(z,t) == (curve(exceptional(z),exceptional(t))
                                       + q*curve(z[1],t[1]))
            count += 1
    return count

if __name__ == '__main__':
    print("Pairs of finite images checked", check_radicals())
    print("Lattice factorizations checked", check_degrees())
    print("Primitive pairings checked", check_sign())
