#!/usr/bin/env python3
"""Finite identities from lift.tex. These checks do not prove existence of fields."""
from itertools import product, permutations
from math import gcd

if not __debug__:
    raise SystemExit("Run without -O")


def moments(n):
    k = sum(range(n)) % n
    assert (2 * k) % n == 0
    assert k == (0 if n % 2 else n // 2)
    for a in range(n):
        translated = [(i - a) % n for i in range(n)]
        # First differences of quadratic lifts, modulo the constant vector.
        h = n * (2 if n % 2 == 0 else 1)
        half = 1 if n % 2 == 0 else pow(2, -1, n)
        val = [half * (i*i - j*j) % h for i, j in enumerate(translated)]
        unit = 2 if n % 2 == 0 else 1
        assert all((val[i] - val[0] - unit * i * a) % h == 0 for i in range(n))
        # Local lift of the diagonal in A, and the sum of its carry.
        carry = [(a - i + j) // n for i, j in enumerate(translated)]
        assert all(a - i + j == n*c for i, (j, c) in enumerate(zip(translated, carry)))
        assert sum(carry) == a
        for b in range(n):
            # dD first moment, and adjoint of the augmentation map n-iota*N.
            moment = sum(t * (b - int(t == a) + int(t == 0)) for t in range(n))
            assert (moment - k*b + a) % n == 0
            assert gcd(n, 2) * k * b % n == 0
    # General affine permutation on a zero-sum vector and a lift of a coboundary.
    for u in range(n):
        if gcd(n, u) != 1:
            continue
        for a in range(n):
            labels = [(a + u*i) % n for i in range(n)]
            assert sorted(labels) == list(range(n))
            for j in range(n):
                assert (labels[j] - labels[0] - u*j) % n == 0


def shapiro(n, l, psi, omega):
    # Delta cyclic of order l acting on C by psi and on mu by omega.
    mod = range(l)
    assert pow(omega, l, n) == pow(psi, l, n) == 1
    alpha = omega*pow(psi, -1, n) % n
    a = next((v for v in range(1, n) if (alpha-1)*v % n == 0), 0)

    def defect(i, j):
        # A carry cocycle plus a nonconstant coboundary.
        return (a*((i+j)//l) + i*i + pow(alpha, i, n)*j*j - ((i+j) % l)**2) % n

    def f(i, d):
        return pow(omega, d, n)*defect((-d) % l, i) % n

    for i, j, b in product(mod, repeat=3):
        assert (pow(alpha, i, n)*defect(j, b) - defect((i+j) % l, b)
                + defect(i, (j+b) % l) - defect(i, j)) % n == 0
        # Evaluation of df(i,j) on e_b.
        lhs = pow(omega, i, n)*f(j, (b-i) % l) - f((i+j) % l, b) + f(i, b)
        assert (lhs - defect(i, j)*pow(psi, b, n)) % n == 0

    # In I semidirect Delta, h is the projection onto I. Check associativity
    # correction dg=-B cup qh on basis inputs. The first translation drops out.
    def g(i, b):
        return -f(i, (b+i) % l)

    for i, j, b, d in product(mod, repeat=4):
        dg = (pow(omega, i, n)*g(j, d) - g((i+j) % l, d)
              + g(i, b) + g(i, (d+j) % l) - g(i, b))
        assert (dg + defect(i, j)*pow(psi, i+j+d, n)) % n == 0
    return l**4


def det(a, p):
    s = 0
    for v in permutations(range(len(a))):
        x = (-1)**sum(v[j] > v[k] for k in range(len(v)) for j in range(k))
        for j in range(len(v)):
            x *= a[j][v[j]]
        s += x
    return s % p


def switches(p, d):
    count = 0
    for entries in product(range(p), repeat=d*d):
        mats = []
        for mask in product((0, 1), repeat=d):
            a = [[entries[d*i+j] + mask[i]*(i == j) for j in range(d)] for i in range(d)]
            mats.append((sum(mask), det(a, p)))
        assert any(z for _, z in mats)
        assert sum((-1)**(d-w)*z for w, z in mats) % p == 1
        count += 1
    return count


if __name__ == "__main__":
    for n in range(2, 49):
        moments(n)
    print("Cyclic degrees 2 to 48: affine action, local lifts, carry and moment identities pass.")
    choices = [(4, 2, 3, 1), (8, 4, 3, 7), (9, 6, 2, 5), (12, 4, 7, 5),
               (16, 8, 3, 5), (25, 10, 4, 9)]
    total = sum(shapiro(*args) for args in choices)
    print("Twisted Shapiro contraction and corrected associativity pass for", total, "basis tuples.")
    total = sum(switches(p, d) for p, d in [(2, 3), (3, 2), (5, 2)])
    print("All binary switches checked on", total, "initial matrices in three characteristics.")
