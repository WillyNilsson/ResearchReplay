"""Finite illustrations for ray.tex. Standard library only."""
from itertools import combinations, product
from math import gcd, isqrt


def row_tests():
    terms = [(1, 0, 0, 0, 0), (0, 1, 0, 0, 0),
             (1, 0, 1, 0, 0), (0, 1, 1, 0, 0),
             (1, 0, 0, -1, 0), (0, 1, 0, -1, 0),
             (1, 0, 0, 0, -1), (0, 1, 0, 0, -1),
             (0, 0, 0, 1, 0), (0, 0, 1, 1, 0),
             (0, 0, 0, 0, 1), (0, 0, 1, 0, 1)]
    pairs = 0
    systems = [terms, [tuple(int(i == j) for j in range(4))+(a,)
                       for i in range(4) for a in range(2)]]
    systems += [[(1,)+w for w in product(range(2), repeat=s)] for s in range(2, 8)]
    for rows in systems:
        for x, y in combinations(rows, 2):
            assert any(abs(x[i]*y[j]-x[j]*y[i]) == 1
                       for i, j in combinations(range(len(x)), 2))
            pairs += 1
    print("row pairs with a unit minor:", pairs)


def norm_tests():
    # A model unramified quadratic extension over the odd primes,
    # including reduction modulo p^2 on principal units.
    count = 0
    for p in (3, 5, 7, 11, 13, 17, 19):
        u = next(a for a in range(1, p) if pow(a, (p-1)//2, p) == p-1)
        n = p*p
        buckets = [0]*n
        for a, b in product(range(n), repeat=2):
            x = (a*a-u*b*b) % n
            if (a % p) or (b % p):
                assert x % p
                buckets[x] += 1
        assert all(m == (p*(p+1) if i % p else 0) for i, m in enumerate(buckets))
        count += sum(buckets)
    print("unramified local unit norms tested:", count)


def weighted_identity():
    # Verify the two reindexings on a finite cyclic group with signed data.
    trials = 0
    for n in range(3, 10):
        f = [((3*i+1) % 7)-3 for i in range(n)]
        h = [((i*i+1) % 5)-2 for i in range(n)]
        m = [max(abs(x), abs(y))+1 for x, y in zip(f, h)]
        delta = [i-(n//2) for i in range(n)]
        s = sum(delta[z]*sum(f[x]*h[(x+z) % n] for x in range(n))**2 for z in range(n))
        rhs = sum(m[u]*m[v]*sum(delta[z]*h[(u+z) % n]*h[(v+z) % n]
                                for z in range(n))**2 for u, v in product(range(n), repeat=2))
        assert s*s <= sum(m)**2 * rhs
        ksum = mass = total = 0
        for a, b, t in product(range(n), repeat=3):
            k = sum(m[(a-z) % n]*m[(b-z) % n]*delta[z]*delta[(z+t) % n]
                    for z in range(n))
            d = m[a]*m[b]*m[(a+t) % n]*m[(b+t) % n]
            mass += d
            ksum += d*k*k
            total += h[a]*h[b]*h[(a+t) % n]*h[(b+t) % n]*k
        assert rhs == total and rhs**2 <= mass*ksum
        trials += 1
    print("weighted transfer identities on cyclic groups:", trials)


def form_examples(limit=150000):
    # Odd split rational primes represented by a form of discriminant -47.
    forms = [(1, 1, 12), (2, 1, 6), (3, 1, 4)]
    primes = bytearray([1])*(limit+1)
    primes[:2] = b"\x00\x00"
    for p in range(2, isqrt(limit)+1):
        if primes[p]:
            primes[p*p::p] = b"\x00"*((limit-p*p)//p+1)
    tags = {}
    points = {}
    for i, (a, b, c) in enumerate(forms):
        assert b*b-4*a*c == -47
        # 4aQ=(2ax+by)^2+47y^2
        for y in range(isqrt(4*a*limit//47)+1):
            bound = isqrt(4*a*limit-47*y*y)
            for x in range((-bound-b*y)//(2*a), (bound-b*y)//(2*a)+1):
                p = a*x*x+b*x*y+c*y*y
                if p > limit or not primes[p] or p % 188 not in (1, 3):
                    continue
                assert gcd(x, y) == 1
                assert tags.setdefault(p, i) == i
                points[p] = (x, y)
    first = sorted(p for p in tags if p % 188 == 1)
    solutions = {}
    for p, q in product(first, repeat=2):
        r = p+2*q
        if r not in tags or p == q:
            continue
        key = tags[p], tags[q], tags[r]
        solutions.setdefault(key, (p, q, r))
    assert len(solutions) == 27
    print("discriminant -47, triples of form classes represented:", len(solutions))
    print("example p+2q=r with the three forms in order:")
    for tag, p in enumerate(solutions[0, 1, 2]):
        a, b, c = forms[tag]
        x, y = points[p]
        assert a*x*x+b*x*y+c*y*y == p
        print(p, "at", (x, y))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so assertions are active")
    row_tests()
    norm_tests()
    weighted_identity()
    form_examples()
