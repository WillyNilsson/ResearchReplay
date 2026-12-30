"""Finite checks for the prime-degree note. Standard library only.

These test character counting and elementary arithmetic. They do not prove
the geometric or Hodge-theoretic assertions in the note.
"""
from collections import Counter
from functools import lru_cache
from itertools import product
from math import factorial, prod


@lru_cache(None)
def partitions(size, rows, ceiling):
    if rows == 0:
        return ((),) if size == 0 else ()
    return tuple(
        (a,) + b for a in range(min(size, ceiling) + 1)
        if rows*a >= size for b in partitions(size-a, rows-1, a)
    )


def tableaux(shape):
    hooks = prod(
        width - j + sum(other > j for other in shape[i+1:])
        for i, width in enumerate(shape) for j in range(width)
    )
    return factorial(sum(shape)) // hooks


@lru_cache(None)
def mixed(n, u, v):
    if (u-v) % n:
        return 0
    shift = (u-v)//n
    return sum(
        tableaux(a) * tableaux(tuple(x-shift for x in a))
        for a in partitions(u, n, u) if a[-1] >= shift
    )


def mixed_walk(n, u, v):
    """Independent check using the Pieri rule with Laurent weights."""
    weights = {(0,)*n: 1}
    for step in (1,)*u + (-1,)*v:
        next_weights = Counter()
        for w, count in weights.items():
            for i, x in enumerate(w):
                if (i and w[i-1] < x+step) or (i+1 < n and w[i+1] > x+step):
                    continue
                new = w[:i] + (x+step,) + w[i+1:]
                next_weights[new] += count
        weights = next_weights
    return sum(c for w, c in weights.items() if w[0] == w[-1])


def matching(p, r):
    return sum(
        factorial(r)//(2**j*factorial(j)*factorial(r-2*j)) * (p-1)**(r-j)
        for j in range(r//2+1)
    )


def primitive(p, repeats):
    """Direct enumeration of ordered tuples, reducing only the diagonal."""
    m, n = sum(repeats), p-2
    total, imbalanced = 0, 0
    for prefix in product(range(p), repeat=m-1):
        labels = prefix + ((-sum(prefix)) % p,)
        active = m - labels.count(0)
        if active % 2:
            continue
        if any(2*sum((b*k) % p for k in labels) != active*p for b in range(1, p)):
            continue
        ways = (p-1)**(m-active)
        det = False
        start = 0
        for r in repeats:
            group = labels[start:start+r]
            start += r
            for a in range(1, (p+1)//2):
                u, v = group.count(a), group.count(p-a)
                det |= (u != v)
                ways *= mixed(n, u, v)
        total += ways
        imbalanced += det*ways
    return total, imbalanced


def check_parity(p):
    """Test the one-extra-block rule on 0 to 4 determinant factors."""
    n = p-2
    tested, passed = 0, 0
    for d in range(5):
        for determinants in product(range(1, p), repeat=d):
            ell = (-n*sum(determinants)) % p
            if ell == 0:
                continue
            tested += 1
            epsilon = {}
            for b in range(1, p):
                labels = [(a*b) % p for a in determinants]
                l = (ell*b) % p
                assert (n*sum(labels)+l) % p == 0
                e = (n*sum(labels)+l)//p - sum(a-1 for a in labels)
                if e not in (0, 1) or (l == 1 and e != 0) or (l == p-1 and e != 1):
                    break
                epsilon[l] = e
            else:
                passed += 1
                assert d % 2
                for l, e in epsilon.items():
                    a = (l*((p+1)//2)) % p
                    assert e == int(l % 2 == 0) == int(2*a < p)
    print(f'p={p}, one arbitrary block, {passed}/{tested} eligible determinant lists')


def example_check():
    for c in (1, 7):
        delta = 5**5*c**4-4**4
        assert (delta % 19 == 0) == (c == 1)
        assert delta % (19*19)
        # Work in F_3[i] modulo i^2 + 1.
        for x, y in product(range(3), repeat=2):
            u, v = 1, 0
            for _ in range(5):
                u, v = (u*x-v*y) % 3, (v*x+u*y) % 3
            assert ((u-x-c) % 3, (v-y) % 3) != (0, 0)
        # Multiply the two irreducibles modulo 2 in ascending order.
        a, b = [1,1,1], [1,0,1,1]
        assert sum(a) % 2 and sum(b) % 2
        polynomial = [0]*6
        for i, s in enumerate(a):
            for j, t in enumerate(b):
                polynomial[i+j] ^= s*t
        assert polynomial == [c%2,1,0,0,0,1]
        print(f'x^5-x-{c}, discriminant {delta}, v_19={int(c==1)}')


def main():
    for n in (3, 5, 9):
        for u, v in product(range(7), repeat=2):
            assert mixed(n, u, v) == mixed_walk(n, u, v)
    print('147 mixed dimensions agree with independent Pieri walks')
    for p, cases in [
            (5, [(1, 1), (2,), (1, 2), (3,), (2, 2), (3, 1), (3, 3), (6,), (4, 3), (4, 4), (8,)]),
            (7, [(1, 1, 1), (3, 2), (5, 1)]),
            (11, [(1, 1, 1), (2, 2), (4,)]),
    ]:
        for repeats in cases:
            count, det = primitive(p, repeats)
            match = prod(matching(p, r) for r in repeats)
            if max(repeats) < p-2:
                assert (count, det) == (match, 0)
            if repeats == (p-2, p-2):
                assert (count, det) == (match+p-1, p-1)
            print(f'p={p}, repeats={repeats}, primitive={count}, imbalanced={det}, matching={match}')
    for p in (5, 7, 11, 13):
        check_parity(p)
    example_check()


if __name__ == '__main__':
    main()
