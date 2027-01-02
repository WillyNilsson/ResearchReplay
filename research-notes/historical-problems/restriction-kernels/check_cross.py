#!/usr/bin/env python3
"""Finite checks for cross.tex. No external packages or arithmetic database."""
from collections import defaultdict
from itertools import combinations, product
from math import gcd


def rank(rows):
    basis = {}
    for x in rows:
        while x:
            t = x.bit_length()
            if t not in basis:
                basis[t] = x
                break
            x ^= basis[t]
    return len(basis)


def subspaces(n):
    # All reduced echelon bases of the given ambient space.
    for d in range(n + 1):
        for piv in combinations(range(n), d):
            free = [(i, j) for i, t in enumerate(piv)
                    for j in range(t + 1, n) if j not in piv]
            for bits in range(1 << len(free)):
                rows = [1 << x for x in piv]
                for k, (i, j) in enumerate(free):
                    if bits >> k & 1:
                        rows[i] |= 1 << j
                yield rows


def span(rows):
    V = [0]
    for x in rows:
        V += [x ^ y for y in V]
    return set(V)


def pairing(A, x, y):
    row = 0
    while x:
        i = x.bit_length() - 1
        row ^= A[i]
        x ^= 1 << i
    return (row & y).bit_count() & 1


def cross(A, r):
    # A has basis ordered by the M index, then the scalar index.
    mask = (1 << r) - 1
    return tuple((A[i] >> r) ^ (A[r+i] & mask) for i in range(r))


def variations(r):
    # Generate by the permitted prime patterns, three rank-one forms
    # per Frobenius triple and one common diagonal per Frobenius.
    m = 1 << r
    for g in range(1, m):
        yield tuple((g << r if (g >> i) & 1 else 0) for i in range(r)) + \
              tuple(g if (g >> i) & 1 else 0 for i in range(r))
    for i, j in combinations(range(r), 2):
        gs = [1 << i, 1 << j, (1 << i) ^ (1 << j)]
        for t in (1, 2, 3):
            A = [0] * (2*r)
            for g in gs:
                u = ((t & 1)*g) ^ ((t >> 1)*g << r)
                for k in range(2*r):
                    if u >> k & 1:
                        A[k] ^= u
            yield tuple(A)


def ranks():
    nr = nz = 0
    for r in (1, 2, 3):
        m = 1 << r
        moves = list(variations(r))
        assert all(not any(cross(A, r)) for A in moves)
        for Z in subspaces(2*r):
            V = span(Z)
            U = {a for a in range(m) if a in V and (a << r) in V}
            d, u = len(Z), rank(U)
            cols = list(combinations(Z, 2))
            actual = rank(sum(pairing(A, x, y) << j
                              for j, (x, y) in enumerate(cols))
                          for A in moves)
            assert actual == d*(d-1)//2 - u*(u-1)//2
            nz += 1
        realized = defaultdict(set)
        pairs = list(combinations(range(2*r), 2))
        for bits in range(1 << len(pairs)):
            A = [0]*(2*r)
            for h, (i, j) in enumerate(pairs):
                if bits >> h & 1:
                    A[i] ^= 1 << j
                    A[j] ^= 1 << i
            realized[cross(A, r)].add(rank(A))
            nr += 1
        assert len(realized) == 1 << (r*(r-1)//2)
        for R, ranks in realized.items():
            assert ranks == set(range(2*((rank(R)+3)//4), 2*r+1, 2))
    assert nz == 5+67+2825
    # Rank-four cross form achieved with a single elementary pair.
    found = set()
    for x, y in combinations(range(1, 256), 2):
        A = [((x >> i & 1)*y) ^ ((y >> i & 1)*x) for i in range(8)]
        R = cross(A, 4)
        assert rank(A) == 2 and rank(R) <= 4
        found.add(R)
    assert len(found) == 64
    print("Subspaces, alternating forms, cross forms from single pairs:",
          nz, nr, len(found))


def filtered():
    checked = 0
    for a, b, c in product(range(4), repeat=3):
        n = 2*(a+b+c)
        if n > 6:
            continue
        def partner(x):
            z = x & ((1 << (2*a))-1)
            return ((z & 0x55) << 1) ^ ((z & 0xaa) >> 1)

        actual = set()
        for Z in subspaces(n):
            d = len(Z)
            B = [sum((((partner(x) & y).bit_count()) & 1) << j
                     for j, y in enumerate(Z)) for x in Z]
            s = rank(B)//2
            m = [d-rank(x & ((1 << h)-1) for x in Z)
                 for h in (2*a, 2*(a+b))]
            actual.add((d, s, *m))
            checked += 1
        predicted = {(d, s, l, j)
                     for d in range(n+1) for s in range(a+1)
                     for l in range(d+1) for j in range(l+1)
                     if 2*s <= d-l <= a+s and l-j <= 2*b and j <= 2*c}
        assert actual == predicted
    print("Subspaces tested for elementary pairing and heights:", checked)


def cochains():
    cups = words = 0
    for a, b, x, u, v, w, t in product(range(2), repeat=7):
        qst = u ^ v ^ (x*b)
        dsum = (a*u) ^ (b*v) ^ ((a ^ b)*qst) ^ u ^ v ^ qst
        assert dsum == ((a*v) ^ (b*u) ^ (a*x*b))
        wst = w ^ t ^ (a*b)
        dw = (a*w) ^ (b*t) ^ ((a ^ b)*wst)
        assert dw == ((a*t) ^ (b*w))
        cups += 1
    for n in (2, 4):
        # Semidirect product of the regular bit module by an elementary group.
        def shift(u, s):
            return sum(((u >> i) & 1) << (s ^ i) for i in range(n))

        def chi(u):
            return u.bit_count() & 1

        def moment(u, s):
            v = chi(u)*s
            for i in range(n):
                if u >> i & 1:
                    v ^= i
            return v

        for u, v, s, t in product(range(1 << n), range(1 << n), range(n), range(n)):
            g = moment(u, s)
            h = moment(v, t)
            st = u ^ shift(v, s)
            assert moment(st, s ^ t) ^ g ^ h == chi(u)*t
            assert moment(u ^ v ^ shift(v, s), s) == g ^ chi(v)*s
            conj = st ^ shift(u, t)
            assert moment(conj, t) == h ^ chi(u)*t ^ chi(v)*s
            words += 1
    print("Cup identities, regular moment and conjugation tests:", cups, words)


def quartic():
    # Compare local roots with the product formula including common factors.
    primes = [2, 5, 13, 17, 29, 37, 41, 73, 89, 97, 257, 281, 353]
    val = {}
    for p in primes:
        mod = 16 if p == 2 else p
        squares = {i*i % mod: i for i in range(1, mod) if i % p}
        for x, root in squares.items():
            symbol = (-1)**((root*root-1)//8) if p == 2 else pow(root, (p-1)//2, p)
            symbol = 1 if symbol == 1 else -1
            q = (-1)**((x-1)//8) if p == 2 else pow(x, (p-1)//4, p)
            assert q % mod == symbol % mod
            val[p, x] = symbol

    def sign(a, b):
        g = gcd(a, b)
        m, n = a//g, b//g
        out = 1
        for p in primes:
            if (a*b) % p:
                continue
            mod = 16 if p == 2 else p
            x = m*pow(n, -1, mod) if g % p == 0 else (b if m % p == 0 else a)
            t = val.get((p, x % mod))
            if t is None:
                return None
            out *= t
        return out

    assert [sign(17, q) for q in (89, 257, 281, 353)] == [-1, -1, 1, 1]
    count = shared = 0
    inputs = [1] + primes + [a*b for a, b in combinations(primes, 2)]
    for a, b in product(inputs, repeat=2):
        t = sign(a, b)
        assert t == sign(b, a)
        if t is None:
            continue
        assert t == sign(a, a*b//gcd(a, b)**2)
        assert sign(a, a) == 1
        count += 1
        if a != b and gcd(a, b) > 1:
            shared += 1
    print("Rational dependent pairs, distinct with common factors:", count, shared)


def dyadic():
    # O_K = Z2[zeta,i]. Write (a,b,c,d)=a+b*zeta+i*(c+d*zeta).
    # At (1-i), solve X^2-uY^2=1+2i*zeta^2 modulo (1-i)^5.
    # X,Y modulo (1-i)^3 suffice. A primitive solution lifts by
    # Hensel (derivative valuation 2). After square scaling, u-1
    # has depth one, so sqrt(u)-1 is an Eisenstein generator.
    def quad(a, b, c, d):
        return a*c-b*d, a*d+b*c-b*d

    def mul(x, y):
        a,b,c,d = x
        h,j,k,l = y
        p,q = quad(a,b,h,j)
        r,s = quad(c,d,k,l)
        t,u = quad(a,b,k,l)
        v,w = quad(c,d,h,j)
        return p-r, q-s, t+v, u+w

    def congruent(x, y):
        a,b,c,d = [r-s for r,s in zip(x,y)]
        return a % 4 == b % 4 == (a-c) % 8 == (b-d) % 8 == 0

    reps = list(product(range(4), range(4), range(2), range(2)))
    squares = [mul(x, x) for x in reps]
    target = (1, 0, -2, -2)
    counts = []
    for u in [(-1, -1, -1, 0), (0, 1, -1, 0)]:
        ys = [tuple(a+b for a,b in zip(target, mul(u, y))) for y in squares]
        counts.append(sum(congruent(x, y) for x in squares for y in ys))
    assert counts[0] and not counts[1]
    assert pow(5, 2, 13) == 12 and pow(5, 6, 13) == 12
    print("Liftable dyadic norm residue pairs:", *counts)


def orders():
    total = flags = 0

    def dot(i, g):
        return (i & g).bit_count() & 1

    for r in range(1, 4):
        G = range(1, 1 << r)
        for c in product(range(3), repeat=len(G)):
            delta = [sum(v for v,g in zip(c,G) if dot(i,g)) for i in G]
            for g, v in zip(G, c):
                assert -2*sum((-1)**dot(i,g)*w for i,w in zip(G, delta)) == (1 << r)*v
            total += 1
        # Each Frobenius contributes at precisely the residue degree jump.
        for n in range(r+1):
            for flag in product(G, repeat=n):
                if rank(flag) != n:
                    continue
                for g in G:
                    weight = 0
                    degree = 1
                    for j, i in enumerate(flag):
                        if dot(i, g) and degree == 1:
                            weight += (1 << j)*(1 << (n-j-1))
                            degree = 2
                    assert 2*weight == (1 << n)*int(any(dot(i, g) for i in flag))
                    flags += 1
    print("Inverted count vectors, flag and Frobenius pairs:", total, flags)


if __name__ == '__main__':
    ranks()
    filtered()
    cochains()
    quartic()
    dyadic()
    orders()
