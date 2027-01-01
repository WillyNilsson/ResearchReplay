#!/usr/bin/env python3
"""Finite checks for blocks.tex. All arithmetic here is exact."""
from fractions import Fraction
from itertools import product

if not __debug__:
    raise SystemExit("Use Python without -O")


def image(h, v):
    return (h & 3 if v & 1 else 0) ^ (h >> 2 if v & 2 else 0)


def compose(h, g):
    return image(h, g & 3) | (image(h, g >> 2) << 2)


def comm(h, g):
    return compose(h, g) ^ compose(g, h)


def test_commutator():
    # An element of End(F_2^2) occupies four bits. Check any two readings.
    # Perpendicularity at t=0 means every input is allowed.
    total = exceptional = 0
    for h, a, b, t, u in product(range(16), range(16), range(16),
                                  range(4), range(4)):
        readings = [(a, t), (b, u), (a ^ b, t ^ u)]
        def valid(A, v):
            C = comm(h, A)
            return not C if not v else not image(C, v)
        if not all(valid(A, v) for A, v in readings):
            continue
        total += 1
        if comm(h, a) or comm(h, b):
            exceptional += 1
            assert any(all(image(h, v) == d*v for _, v in readings)
                       for d in (0, 1))
    return total, exceptional


def test_centralizers():
    auto = [h for h in range(16) if len({image(h, x) for x in range(4)}) == 4]
    I = 1 | (2 << 2)
    assert len(auto) == 6
    end = lambda g: {h for h in range(16) if not comm(g, h)}
    assert set.intersection(*(end(g) for g in auto)) == {0, I}
    assert end(1) == {0, 1, 8, I}
    for g in auto:
        if g == I:
            continue
        fix = [x for x in range(1, 4) if image(g, x) == x]
        assert len(end(g)) == 4
        if fix:
            assert len(fix) == 1
            N = g ^ I
            assert compose(N, N) == 0
            assert end(g) == {0, I, N, g}
            for h in end(g) - {0, I}:
                for v in set(range(1, 4))-set(fix):
                    assert image(h, v) not in (0, v)
            for A in end(N):
                assert bool(A & 1) == bool(A & 8)
                assert image(A, fix[0]) in (0, fix[0])
        else:
            assert all(image(h, v) not in (0, v)
                       for h in end(g) - {0, I} for v in range(1, 4))
    return len(auto)


def spans(n):
    zero = frozenset([0])
    seen = {zero}
    todo = [zero]
    while todo:
        H = todo.pop()
        for x in range(1, 1 << n):
            if x not in H:
                J = H | frozenset(h ^ x for h in H)
                if J not in seen:
                    todo.append(J)
                    seen.add(J)
    return seen


def test_graphs():
    # Coordinates are three marked planes, with the newest in the low bits.
    all_groups = spans(6)
    assert len(all_groups) == 2825
    types = [0, 0, 0, 0]
    for H in all_groups:
        J = {h >> 2 for h in H}
        U = {h for h in H if h < 4}
        assert len(H) == len(U)*len(J)
        graph = {g: {h & 3 for h in H if h >> 2 == g} for g in J}
        assert all({x ^ min(s) for x in s} == U for s in graph.values())
        assert all((min(graph[g]) ^ min(graph[j])) in graph[g ^ j]
                   for g, j in product(J, repeat=2))
        if len(U) == 4:
            case = 0
        elif len(U) == 2:
            case = 1
        elif any(min(s) for s in graph.values()):
            case = 2
        else:
            case = 3
        types[case] += 1
        assert (case == 3) == all((h & 3) == 0 for h in H)
        # Compare stepwise graph decisions with containment in marked
        # fields, including dependent, repeated and zero labels.
        for labels in ((1, 2, 4), (1, 2, 3), (0, 1, 1)):
            path = {0}
            L = H
            for label in labels:
                P = {h >> 2 for h in L}
                vertical = {h for h in L if h < 4}
                # Graph zero iff the zero lift of each projected
                # element occurs. Only a trivial vertical group counts.
                if len(vertical) == 1 and all((g << 2) in L for g in P):
                    path |= {a ^ label for a in path}
                L = P
            chosen = [labels[i] for i in range(3)
                      if not any((h >> (2*i)) & 3 for h in H)]
            direct = set()
            for terms in product(*[(0, c) for c in chosen]):
                val = 0
                for c in terms:
                    val ^= c
                direct.add(val)
            assert path == direct
    return types


def squareclass2(x):
    x = Fraction(x)
    a, b = x.numerator, x.denominator
    assert a
    v = (abs(a) & -abs(a)).bit_length() - (b & -b).bit_length()
    y = x / Fraction(2)**v
    return (v % 2, (y.numerator*pow(y.denominator, -1, 8)) % 8)


def test_dyadic():
    # Probe rational x values by the exact square criterion in Q_2.
    expected = {1: {1, 2, 5, 10}, 5: {1, 5}, 2: {1}, 10: {1}}
    sizes = []
    for d, wanted in expected.items():
        values = set()
        for v in range(-8, 11):
            for u in range(1, 256, 2):
                x = Fraction(2)**v * u
                if squareclass2(x*(x*x + 4*d*d)) == (0, 1):
                    values.add(squareclass2(x))
        assert values == {squareclass2(j) for j in wanted}
        sizes.append(len(values))
    assert squareclass2(145) == (0, 1)
    assert {x % 16 for x in range(32) if (x*x - 145) % 32 == 0} == {7, 9}
    assert (9*5 + 8*10, 8*5 - 9*10) == (25*5, -25*2)
    assert 5*(5**2 + 4*5**2) == 25**2
    return sizes


def test_cm_matrix():
    # m(d) for d = 2 times a squarefree product of odd primes < 22
    # or d = 82, 246. Direct enumeration vs linear equations.
    def bit(v, p):
        assert v % p
        return int(pow(v, (p-1)//2, p) != 1)
    def bound(primes):
        P = [p for p in primes if p % 4 == 1]
        Q = [p for p in primes if p % 4 == 3]
        d = 2
        for p in primes:
            d *= p
        def tests(e):
            c = 1
            for i, p in enumerate(P):
                if e >> i & 1:
                    c *= p
            v = [int(c % 8 != 1)] + [bit(c, q) for q in Q]
            for i, p in enumerate(P):
                if e >> i & 1:
                    v.append(bit((c//p)*(d//p), p))
                else:
                    v.append(bit(c, p))
            return sum(w << j for j, w in enumerate(v))
        basis = [tests(1 << i) for i in range(len(P))]
        n = 0
        for e in range(1 << len(P)):
            pred = 0
            for i, v in enumerate(basis):
                if e >> i & 1:
                    pred ^= v
            assert pred == tests(e)
            n += pred == 0
        assert n and not (n & (n-1))
        if not P or (len(P) == 1 and P[0] % 8 == 5):
            assert n == 1
        return n.bit_length()-1
    primes = [3, 5, 7, 11, 13, 17, 19]
    dims = [bound([p for j,p in enumerate(primes) if e >> j & 1])
            for e in range(1 << len(primes))]
    assert bound([41]) == 1 and bound([3,41]) == 0
    return len(dims) + 2


def test_odd():
    total = 0
    for p in (5, 13, 17, 29, 37, 41):
        roots = {x*x % p for x in range(p)}
        i = next(x for x in range(p) if x*x % p == p-1)
        for t in range(1, p):
            for s in (i*t % p, -i*t % p):
                ns = [(s+i*t)**2 % p, (s-i*t)**2 % p]
                assert ns.count(0) == 1
                b = max(ns)
                assert b in roots and (-b) % p in roots
                for X in range(p):
                    if X*X*(X-b) % p in roots:
                        assert (X-b) % p in roots
                    total += 1
    return total


def test_conic():
    # Projective translations by distinct nonzero 2-torsion anticommute.
    def multiply(A, B):
        a, b, c, d = A
        x, y, z, w = B
        return a*x+b*z, a*y+b*w, c*x+d*z, c*y+d*w

    total = 0
    for roots in product(range(-4, 5), repeat=3):
        if len(set(roots)) != 3:
            continue
        def deriv(v):
            a, b = [v-u for u in roots if u != v]
            return a*b

        A = [(v, deriv(v)-v*v, 1, -v) for v in roots]
        for j in range(3):
            p, q = A[j], A[(j+1) % 3]
            assert multiply(p, q) == tuple(-x for x in multiply(q, p))
        x = Fraction(17, 3)
        vec = [(x-v)**2-deriv(v) for v in roots]
        assert sum(z*z/deriv(v) for v, z in zip(roots, vec)) == 0
        for i, v in enumerate(roots):
            y = v + deriv(v)/(x-v)
            new = [(y-w)**2-deriv(w) for w in roots]
            assert all(new[j]*(x-v)**2 == (-1 if i == j else 1)*z*deriv(v)
                       for j, z in enumerate(vec))
            total += 1
    return total


def legendre_bit(n, p):
    s = pow(n, (p-1)//2, p)
    assert s in (1, p-1)
    return int(s != 1)


def test_auxiliary():
    # The explicit obstruction over Q(sqrt(6)).
    from math import prod, isqrt
    R = (19, 23, 71)
    A, B = 19, 23*71
    Q = A**2 + B**2
    u = 2*A*B*Q
    for p in (2, 3, 5, *R, 41, 1301):
        assert all(p % j for j in range(2, isqrt(p)+1))
    assert Q == 2*25*41*1301
    assert squareclass2(u) == (0, 7) and squareclass2(Q) == (1, 5)
    assert squareclass2(6*u)[0] == 1
    assert all(r % 4 == 3 and not legendre_bit(6, r) for r in R)
    assert legendre_bit(6, 41)
    assert not legendre_bit(6, 1301)
    assert 1301 % 8 == 5 and legendre_bit(2, 1301)
    assert not legendre_bit(4*u//Q, 1301)
    classes = (-1, 2, 3, 41, 1301)
    columns = [sum(legendre_bit(v,r) << j for j,r in enumerate(R)) for v in classes]
    assert columns == [7, 1, 1, 5, 4]
    candidates = []
    for exps in product((0, 1), repeat=5):
        val = prod(v**e for v,e in zip(classes, exps))
        if all(not legendre_bit(val,r) for r in R):
            candidates.append(val)
    assert set(candidates) == {1, 6, 2*41*1301, 3*41*1301}
    return Q, u, columns, sorted(candidates)


def test_prime_factors():
    # Local zero counts outside the fixed congruences, including the
    # six linear forms of the positive-ratio version. Use two sample
    # rotations (3+i)^2 and (2+3i)^2 for counting only.
    counts = [0, 0]
    for p in range(5, 130, 2):
        if any(p % j == 0 for j in range(2, p)):
            continue
        for j, gammas in enumerate([[(1,0)], [(1,0),(8,6),(-5,12)]]):
            lines = [(a, -b) for a,b in gammas] + [(b, a) for a,b in gammas]
            k = len(lines)
            if p < k+3 or any((a*d - b*c) % p == 0
                              for i,(a,b) in enumerate(lines) for c,d in lines[:i]):
                continue
            zeros = sum((x*x+y*y) % p == 0 or any((a*x+b*y) % p == 0
                                                   for a,b in lines)
                        for x,y in product(range(p),repeat=2))
            assert zeros == 1+(k+1+(-1 if p % 4 == 3 else 1))*(p-1)
            assert zeros < p*p
            counts[j] += 1
    assert min(counts) >= 20
    return counts


if __name__ == "__main__":
    print("Paired matrix readings satisfying the constraints, and those with nonzero commutator",
          test_commutator())
    print("Invertible two-dimensional actions checked", test_centralizers())
    print("Subgroups by new relative degree 1, 2, 4 mixed, 4 unmixed", test_graphs())
    print("Dyadic first-coordinate counts for 1, 5, 2, 10", test_dyadic())
    print("CM parameter tests", test_cm_matrix())
    print("Odd residue tests", test_odd())
    print("Conic translation tests", test_conic())
    print("Moving-point obstruction Q, parameter, columns and candidates", test_auxiliary())
    print("Two-form and six-form local counts", test_prime_factors())
