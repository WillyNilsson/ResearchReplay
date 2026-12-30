"""Finite checks for real.tex, using exact arithmetic.

Willy Nilsson, with substantial AI assistance.
These computations check signs, factors and some normalization conventions.
They do not construct cohomology or test the geometric inputs.
"""
from itertools import product, permutations
from math import comb, factorial
from random import Random

from sympy import I, Matrix, Rational, eye, kronecker_product, zeros


def choose(n, i):
    return comb(n, i) if 0 <= i <= n else 0


def lift(n, r, length, j):
    """Solve primitivity on a single Lefschetz string, normalized at z=-L."""
    e = n + length - r
    depth = n - r + 2*j
    # In positions L^a z^(j-a) with the primitive generator suppressed.
    # After h^(e+1), the L powers present are depth-j+1,...,depth.
    rows = [[choose(e + 1, i - a) for a in range(j+1)]
            for i in range(depth-j+1, depth+1)]
    rows.append([(-1)**(j-a) for a in range(j+1)])
    x = Matrix(rows).inv()[:, -1]
    # Check every term of h^e x = c times the full high lift D_L.
    c = sum(x[a]*choose(e, depth-j-a) for a in range(j+1))
    assert c != 0 and c.is_Rational
    for i in range(j+1):
        weight = sum(x[a]*choose(e, depth-j+i-a) for a in range(j+1))
        assert weight == (-1)**i*c
    assert (-1)**j * c > 0
    if j == 0:
        assert c == comb(e, length)


def projective_relation(s, d):
    """Reduce W^2 directly in Q[H,z,u] modulo the rank-(s+1) relation.

    Keys below give the H, z and u exponents in this order.
    """
    l = s-d
    a, alpha, y = 3, 5, Rational(-7, 11)
    out = 0
    for pm in (-1, 1):
        # c_i = C(s+1,i) D^i ± alpha C(s+1-d,i-d) y H^d D^(i-d)
        c = {}
        for i in range(s+2):
            for h in range(max(0, i-l), min(d, i)+1):
                coef = comb(s+1, i)*comb(i, h)*a**h
                if h == d:
                    coef += pm*alpha*choose(s+1-d, i-d)*y
                c[i, h, i-h] = coef
        assert all(i <= s for i, h, z in c)
        w = {(h, z, s-i): (-1)**i*v for (i, h, z), v in c.items()}
        acc = {}
        for (h, z, j), v in w.items():
            for (p, q, k), t in w.items():
                if h+p <= d and z+q <= l:
                    key = (h+p, z+q, j+k)
                    acc[key] = acc.get(key, 0) + v*t
        for deg in range(2*s, s, -1):
            for (h, z, j), t in list(acc.items()):
                if j != deg:
                    continue
                del acc[h, z, j]
                for (i, p, q), v in c.items():
                    if i and h+p <= d and z+q <= l:
                        key = (h+p, z+q, j-i)
                        acc[key] = acc.get(key, 0) + (-1)**(i-1)*v*t
        pred = (s+1)*comb(s, d)*a**d + pm*alpha*(s-d+1)*y
        assert acc[d, l, s] == (-1)**s*pred
        out += 1
    return out


def cofactor(b, alternating, rng):
    """Compare insertion in a top exterior tensor with the inverse matrix."""
    def sample(m, n):
        return Matrix(m, n, lambda i, j: rng.randint(-7, 7))

    m = zeros(b)
    while m.det() == 0:
        x = sample(b, b)
        m = x + (-1)**alternating*x.T
    u, w = sample(b, 1), sample(b, 1)
    # First column pair is u,w. Group the remaining pairs of m and alternate.
    def sign(p):
        return (-1)**sum(x > z for i, x in enumerate(p) for z in p[i+1:])

    perms = [(p, sign(p)) for p in permutations(range(b))]
    t = 0
    for p, sp in perms:
        for q, sq in perms:
            term = sp*sq*u[p[0]]*w[q[0]]
            for i in range(1, b):
                term *= m[p[i], q[i]]
            t += term
    assert t == factorial(b-1)*m.det()*(w.T*m.inv()*u)[0]


def compact_words():
    """Check all parity patterns of length 1 through 5 in dimension two."""
    count = 0
    omega = Matrix([[0, 1], [-1, 0]])
    for n in range(1, 6):
        for parities in product(range(2), repeat=n):
            g, j = eye(1), eye(1)
            for p in parities:
                g = kronecker_product(g, omega if p else eye(2))
                j = kronecker_product(j, -omega if p else eye(2))
            v = Matrix([a + (a % 3)*I for a in range(g.rows)])
            assert j*j == (-1)**sum(parities)*eye(g.rows)
            assert g*j == eye(g.rows)
            assert j.T*g*j == g
            if sum(parities) % 2 == 0:
                u = v + j*v.conjugate()
                assert j*u.conjugate() == u
                assert (u.T*g*u)[0].expand() == (u.T*u.conjugate())[0].expand()
            count += 1
    return count


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    count = 0
    for n in range(11):
        for r in range(n+1):
            for length in (2*n+1, 2*n+7):
                for j in range(1+r//2):
                    lift(n, r, length, j)
                    count += 1
    print(count, "normalized Lefschetz lifts")
    print(sum(projective_relation(s, d) for d in range(2, 9)
              for s in range(d+3, d+8)), "projective bundle reductions")
    rng = Random(42)
    cnt = 0
    for b in range(1, 6):
        for alternating in range(1 + (b % 2 == 0)):
            cofactor(b, alternating, rng)
            cnt += 1
    print(cnt, "alternating-tensor cofactor tests")
    print(compact_words(), "compact model checks")
    cnt = 0
    for t in range(1, 7):
        for r in product(range(6), repeat=t):
            if sum(r) % 2:
                continue
            sign = sum(x*y for i, x in enumerate(r) for y in r[i+1:])
            assert (sum(r)//2+sign-sum(x//2 for x in r)) % 2 == 0
            cnt += 1
    print(cnt, "Koszul sign tests")


if __name__ == "__main__":
    main()
