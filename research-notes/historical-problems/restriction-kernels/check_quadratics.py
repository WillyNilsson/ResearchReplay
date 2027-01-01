#!/usr/bin/env python3
"""Finite tests for quadratics.tex. Requires only the Python standard library.

These check lattice counts in small boxes over Q, character calculations
and finite group identities. They cannot prove an asymptotic or a statement
about all Selmer groups.
"""

from itertools import product
from math import gcd


def require(condition):
    if not condition:
        raise AssertionError("finite comparison failed")


def quartic(u, v):
    return u**4 - u * v**3 + v**4


def primes(n):
    flags = bytearray([1]) * (n + 1)
    for p in range(2, n + 1):
        if flags[p]:
            yield p
            for q in range(p * p, n + 1, p):
                flags[q] = 0


def factor(value, small):
    out = {}
    for p in small:
        if p * p > value:
            break
        while value % p == 0:
            out[p] = out.get(p, 0) + 1
            value //= p
    if value > 1:
        out[value] = 1
    return out


def quartic_test(n):
    # Modulo 2, t^4+t+1 has no linear factor and its reduction modulo
    # t^2+t+1 is 1. This certifies irreducibility over the rationals.
    require(all(quartic(t, 1) % 2 for t in (0, 1)))
    g = 0b10011
    while g.bit_length() >= 3:
        g ^= 0b111 << (g.bit_length() - 3)
    require(g == 1)
    bound = 2 * n**2
    small = tuple(primes(bound))
    by_prime = {}
    owners = {}
    total = hit = 0
    for v in range(1, n + 1):
        for u in range(1, n + 1):
            if gcd(u, v) != 1:
                continue
            total += 1
            num = quartic(u, v)
            require(0 < num <= 2 * n**4)
            factors = factor(num, small)
            require(num == multiply(p**a for p, a in factors.items()))
            large = [p for p in factors if p > bound]
            require(len(large) <= 1)
            if not large:
                continue
            p = large[0]
            hit += 1
            require(factors[p] == 1)
            root = (u * pow(v, -1, p)) % p
            require(quartic(root, 1) % p == 0)
            rows = by_prime.setdefault(p, {})
            require(root not in rows)
            rows[root] = (u, v)
            require(len(rows) <= 4)
            owners.setdefault(p, factors)
    require(owners and len(owners) * 4 >= hit)
    for p, factors in owners.items():
        # Restriction to these columns is the identity matrix modulo 2.
        require({q for q, a in factors.items() if q in owners and a % 2} == {p})
    print(f"box {n}: {total} primitive, {hit} large-prime pairs, "
          f"{len(owners)} independent squareclasses")


def multiply(values):
    result = 1
    for value in values:
        result *= value
    return result


def subspaces(r):
    todo = [frozenset({0})]
    seen = set(todo)
    while todo:
        space = todo.pop()
        yield space
        for v in range(1, 1 << r):
            if v not in space:
                nxt = space.union(v ^ w for w in space)
                if nxt not in seen:
                    todo.append(nxt)
                    seen.add(nxt)


def dot(a, b):
    return (a & b).bit_count() & 1


def flags(r):
    mixed = pure = intervals = 0
    spaces = list(subspaces(r))
    for space in spaces:
        cuts = [frozenset(x for x in space if x < 1 << i) for i in range(r + 1)]
        for i in range(r):
            new = cuts[i + 1] - cuts[i]
            if not new:
                continue
            require(len(new) == len(cuts[i]))
            bit = 1 << i
            witnesses = [v for v in range(1, bit)
                         if all(not dot(v, w) for w in cuts[i])]
            fired = [v for v in witnesses if all(dot(v, w) for w in new)]
            require(bool(fired) == (bit not in space))
            if fired:
                mixed += 1
            else:
                pure += 1
        for a in range(r + 1):
            for b in range(a + 1, r + 1):
                small, big = cuts[a], cuts[b]
                if len(big) < 4 * len(small):
                    continue
                intervals += 1
                axes = {1 << i for i in range(a, b)}
                require(any(not axes.intersection(x ^ w for w in small)
                            for x in big - small))
    print(f"rank {r}: {len(spaces)} subspaces, {pure} pure and {mixed} mixed "
          f"jumps, {intervals} intervals of degree at least four")


def action(g, v):
    return (g[0] if v & 1 else 0) ^ (g[1] if v & 2 else 0)


def compose(g, h):
    return tuple(action(g, v) for v in h)


def centralizer_test():
    maps = list(product(range(4), repeat=2))
    gl = [g for g in maps if 0 not in g and g[0] != g[1]]
    require(len(gl) == 6)
    identity = (1, 2)
    groups = {frozenset({identity}), frozenset(gl)}
    for g in gl:
        groups.add(frozenset({identity, g, compose(g, g)}))
    require(len(groups) == 6)
    cases = 0
    for group in groups:
        ring = [h for h in maps if all(compose(h, g) == compose(g, h)
                                      for g in group)]
        if len(group) >= 3:
            require(len(ring) == (4 if len(group) == 3 else 2))
            require(all(h == (0, 0) or h in gl for h in ring))
        if len(group) == 2:
            g = next(iter(group - {identity}))
            require({v for v in range(4) if action(g, v) == v} ==
                    {v ^ action(g, v) for v in range(4)})
        for space in subspaces(2):
            if any(action(g, v) not in space for v in space for g in group):
                continue
            for h in maps:
                if all(action(h, action(g, v)) == action(g, action(h, v))
                       for g in group for v in space):
                    require(any(all(action(h, v) == action(a, v) for v in space)
                                for a in ring))
                    cases += 1
    print(f"{len(groups)} residual groups, {cases} equivariant restriction tests")


def norm_test():
    # Coordinates 0 and 1 are ground labels of points. Other bits are
    # auxiliary class coordinates. A sign point contributes label s_i.
    # Enlarge the direct sum of the invariant lattice and sign axes by
    # halves for every binary relation. Compute norms modulo n directly
    # by summing sign changes on these half-integral vectors.
    cases = 0
    for rank in (1, 2, 3):
        n = 1 << rank
        for labels in product(range(8), repeat=rank):
            if len({xor_sum(labels[i] for i in range(rank) if mask >> i & 1)
                    for mask in range(n)}) != n:
                continue
            got = set()
            want = set()
            for mask in range(n):
                s = xor_sum(labels[i] for i in range(rank) if mask >> i & 1)
                if s < 4:
                    want.add(tuple((n // 2) * (s >> j & 1) for j in range(2)))
                for a in range(4):
                    if a ^ s:
                        continue
                    v = [a & 1, (a >> 1) & 1]
                    v.extend(mask >> i & 1 for i in range(rank))
                    doubled = [sum(x * (-1 if j >= 2 and g >> (j - 2) & 1
                                          else 1) for g in range(n))
                               for j, x in enumerate(v)]
                    require(not any(doubled[2:]) and not any(x % 2 for x in doubled))
                    got.add(tuple((x // 2) % n for x in doubled[:2]))
            require(got == want)
            cases += 1
    print(f"{cases} sign-lattice norm comparisons")


def xor_sum(values):
    result = 0
    for value in values:
        result ^= value
    return result



def moving_square_test(limit=85):
    # Test triangular independence when some marker primes can occur
    # at quite different scales, with a square part stripped first.
    small = tuple(primes(2 * limit**2))
    marker_rows = {}
    choices = set()
    for v in range(1, limit + 1):
        for u in range(1, limit + 1):
            if gcd(u, v) != 1:
                continue
            factors = factor(quartic(u, v), small)
            scale = max(u, v)
            large = [p for p in factors if p > 2 * scale**2]
            if not large:
                continue
            require(len(large) == 1)
            p = large[0]
            rad = multiply(t for t, e in factors.items() if e % 2)
            square = multiply(t**(e // 2) for t, e in factors.items())
            require(1 == factors[p] and rad * square**2 == quartic(u, v))
            require(rad % p == 0)
            choices.add(square)
            root = (u * pow(v, -1, p)) % p
            table = marker_rows.setdefault(p, {})
            require(root not in table and len(table) < 4)
            table[root] = (rad, scale)
    for p in marker_rows:
        for rad, scale in marker_rows[p].values():
            require(rad // p < 2 * scale**2 < p)
    require(len(choices) > 1)
    print(f"moving squares: {len(choices)} square parts, "
          f"{len(marker_rows)} distinct triangular markers")


if __name__ == "__main__":
    for size in (12, 31, 64):
        quartic_test(size)
    moving_square_test()
    centralizer_test()
    for rank in (2, 3, 4, 5):
        flags(rank)
    norm_test()
    for level in range(1, 33):
        require(1 + 6 * sum(4**i for i in range(level - 1))
                == 2 * 4**(level - 1) - 1)
    print("32 degree comparisons")
