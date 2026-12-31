"""Small independent checks for the singular supports draft, Python 3.10+.

This verifies exterior signs and selected characters. It cannot test
specialization, geometric arguments, or the quantified statements.
"""
from itertools import permutations, combinations_with_replacement
from math import comb, prod
from fractions import Fraction


def parity(t):
    return (-1) ** sum(a > b for i, a in enumerate(t) for b in t[i + 1:])


def wedge(*fs):
    s = {(): 1}
    for f in fs:
        u = {}
        for I, a in s.items():
            for J, b in f.items():
                t = I + J
                if len(set(t)) < len(t):
                    continue
                z = tuple(sorted(t))
                u[z] = u.get(z, 0) + parity(t)*a*b
        s = {z: v for z, v in u.items() if v}
    return s


def lin(*v):
    return {(i,): a for i, a in v}


def bar(f):
    g = {}
    for I, a in f.items():
        t = tuple((i+6) % 12 for i in I)
        g[tuple(sorted(t))] = a.conjugate()*parity(t)
    return g


u = [lin((i, 1)) for i in range(6)]
theta = [wedge({(): 1j}, v, bar(v)) for v in u]
top = tuple(range(12))
volume = wedge(*theta)[top]


def pair(x, y, eta, r):
    # Complex numbers here are exact small Gaussian integers.
    return (1j ** ((r*r) % 4) *
            wedge(x, bar(y), eta).get(top, 0) / volume)


def signs():
    e = [lin((a, 1), (5, 1)) for a in (3, 4)]
    f = [lin((a+6, 1), (11, -1)) for a in (3, 4)]
    xx = [wedge(*u[:3], a, b) for a, b in zip(e, f)]
    gram = [[pair(x, y, theta[5], 3) for y in xx] for x in xx]
    assert gram[0][0] == gram[1][1] == 0
    assert gram[0][1] == gram[1][0].conjugate() != 0
    for s in range(4):
        yy = [wedge(*u[:s], a) for a in e]
        eta = wedge(*theta[s:5])
        assert all(pair(x, y, eta, s+1) == 1 for x in yy for y in yy)
    for t in ((1, 1, -2), (1, -1, 0)):
        v = {k: b*a for b, w in zip(t, theta[3:]) for k, a in w.items()}
        x = wedge(*u[:3], v)
        assert pair(x, x, theta[5], 3) == 2*t[0]*t[1]
    print("Sixfold Gram matrix", gram)


def dim(w):
    return prod(Fraction(w[i]-w[k]+k-i, k-i) for k in range(len(w))
                for i in range(k))


PERMS = [(p, parity(p)) for p in permutations(range(6))]


def multiplicity(w, m, j):
    # Weyl alternation of the torus character for m standard and
    # m dual copies. Sum over determinant shifts to restrict to SL(6).
    total = 0
    for k in range(-m-w[-1], m-w[0]+1):
        for p, sign in PERMS:
            t = [abs(w[i]+k+p[i]-i) for i in range(6)]
            if max(t) > m:
                continue
            assert sum(t) >= j
            if sum(t) == j:
                total += sign*prod(comb(m, i) for i in t)
    return total


def weights():
    tests = 0
    for m in range(1, 7):
        for c, d, b, a in combinations_with_replacement(range(1, m+1), 4):
            w = a, b, d, c, 0, -m
            j = m+a+b+d+c
            ht = (a-b+1)*(b-d+1)*(a-d+2)*(c+1)*(m+1)*(m+c+2)
            assert ht == 4*dim(w[:3])*dim(w[3:])
            cols = [sum(x >= i for x in w[:4]) for i in range(1, m+1)]
            M = dim(cols)
            assert M == multiplicity(w, m, j)
            assert M >= comb(m, b)
            if a == b == d == m:
                assert M == comb(m, c)
            tests += 1
    print("Highest weights tested", tests)


if __name__ == "__main__":
    signs()
    weights()
