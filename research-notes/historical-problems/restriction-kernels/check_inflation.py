#!/usr/bin/env python3
"""Finite calculations for inflation.tex. Uses only Python's standard library.

These check group algebra and cohomological input in explicit examples.
They do not construct number fields or certify arithmetic conclusions.
"""

from collections import Counter
from itertools import product


def check(ok):
    if not ok:
        raise AssertionError("finite test failed")


def closure(gens, multiply, one=0):
    seen = {one}
    todo = [one]
    while todo:
        g = todo.pop()
        for a in gens:
            v = multiply(g, a)
            if v not in seen:
                seen.add(v)
                todo.append(v)
    return frozenset(seen)


def subgroups(elems, mul):
    seen = {frozenset([0])}
    todo = list(seen)
    while todo:
        h = todo.pop()
        for a in set(elems) - h:
            new = closure(list(h) + [a], mul)
            if new not in seen:
                seen.add(new)
                todo.append(new)
    return seen


def dihedral(x, y):
    """x=r^j s^k with j=x mod 4 and k=x//4."""
    return ((x ^ y) & 4) + ((x + (-1 if x & 4 else 1) * y) % 4)


def crossed(mul, action, mod):
    """Solve multiplicative cocycle law in exponents, extending two generators."""
    gens = (1, 4)
    elements = list(range(8))
    answers = set()
    for a, b in product(range(mod), repeat=2):
        tab = {0: 0}
        tasks = [0]
        bad = False
        while tasks:
            x = tasks.pop()
            for u, t in zip(gens, (a, b)):
                y = mul(x, u)
                w = (tab[x] + action(x) * t) % mod
                if y in tab:
                    bad |= tab[y] != w
                else:
                    tab[y] = w
                    tasks.append(y)
        if bad:
            continue
        row = tuple(tab[x] for x in elements)
        check(all((row[x] + action(x) * row[y] - row[mul(x, y)]) % mod == 0
                  for x, y in product(elements, repeat=2)))
        answers.add(row)
    ker = {u for u in elements if all(row[u] == 0 for row in answers)}
    # Exact sums of fourth roots, testing the integral transfer coefficient.
    for u in elements:
        counts = Counter((4 // mod) * row[u] for row in answers)
        check(counts[1] == counts[3])
        check(counts[0] - counts[2] == (len(answers) if u in ker else 0))
    return len(answers), ker


def groups_and_transfers():
    elems = list(range(8))
    mul = dihedral
    sets = subgroups(elems, mul)
    check(len(sets) == 10)
    inverse = {x: next(y for y in elems if mul(x, y) == 0) for x in elems}
    def conj(x, y):
        return mul(mul(x, y), inverse[x])

    n_cosets = 0
    for h, j in product(sets, repeat=2):
        rem = set(elems)
        visits = Counter()
        while rem:
            g = min(rem)
            k = h & {conj(g, t) for t in j}
            todo = set(h)
            reps = []
            while todo:
                a = min(todo)
                reps.append(a)
                todo -= {mul(a, b) for b in k}
            orbit = [mul(mul(a, g), t) for a, t in product(reps, j)]
            check(set(orbit) <= rem)
            visits.update(orbit)
            rem -= set(orbit)
            check(len(orbit) * len(k) == len(h) * len(j))
            # The coefficient sum over K lies in the invariants even
            # when reflection acts on Gaussian integers by conjugation.
            for re, im in product(range(3), repeat=2):
                imag = sum((-1 if a & 4 else 1) * im for a in k)
                check(all(not (a & 4) or imag == 0 for a in k))
                check(sum(re for _ in k) == len(k) * re)
            n_cosets += 1
        check(visits == Counter(elems))
    check(crossed(mul, lambda x: 1, 2) == (4, {0, 2}))
    check(crossed(mul, lambda x: -1 if x & 4 else 1, 4) == (16, {0}))
    n, ker = crossed(mul, lambda x: -1 if x & 1 else 1, 4)
    check(2 in ker and 1 not in ker and n > 0)
    cyc = lambda x, y: (x + y) % 8
    check(crossed(cyc, lambda x: 1, 2) == (2, {0, 2, 4, 6}))
    check(crossed(cyc, lambda x: 1, 4) == (4, {0, 4}))
    print("D8 double cosets:", n_cosets, "over", len(sets)**2, "subgroup pairs")
    print("D8 sign and fourth-root cocycles: 4 and 16, mutual kernels of order 2 and 1")
    print("D8 alternative action retains r^2. C8 signs and fourth roots retain r^4.")


def norm_product(e, lines, mul=lambda x, y: x ^ y):
    """Numerator of product of three complementary projectors on [1]."""
    coeff = Counter({e: 1})
    for b in lines:
        new = Counter()
        for x, c in coeff.items():
            new[x] += c
            new[mul(x, b)] -= c
        coeff = new
    return all(v == 0 for v in coeff.values())


def p_mul(x, y):
    # Low bits x,y,z1,z2,rx,ry in that word order. Moving a y past
    # an x contributes the central commutator z1.
    return x ^ y ^ (4 if x & 2 and y & 1 else 0)


def compose(a, b):
    return tuple(a[b[x]] for x in range(64))


def family():
    def auto(rx, ry, zrx, zry):
        return tuple(v ^ (rx if v & 1 else 0) ^ (ry if v & 2 else 0)
                     ^ (zrx if v & 16 else 0) ^ (zry if v & 32 else 0)
                     for v in range(64))
    a = auto(16, 32, 0, 0)
    b = auto(0, 0, 4, 8)
    c = auto(0, 0, 8, 12)
    identity = tuple(range(64))
    for perm in (a, b, c):
        check(compose(perm, perm) == identity)
        check(all(perm[p_mul(x, y)] == p_mul(perm[x], perm[y])
                  for x, y in product(range(64), repeat=2)))
    perms = sorted(closure((a, b, c), compose, identity))
    check(len(perms) == 32 and perms[0] == identity)
    pos = {p: i for i, p in enumerate(perms)}
    table = [[pos[compose(x, y)] for y in perms] for x in perms]
    def mul(g, h):
        return (table[g >> 6][h >> 6] << 6) | p_mul(g & 63, perms[g >> 6][h & 63])
    def aut_elem(p):
        return pos[p] << 6
    def fourth(g):
        return mul(mul(g, g), mul(g, g))
    def comm(g, h):
        return mul(mul(g, h), mul(inv[g], inv[h]))

    group = range(64 * len(perms))
    gen = (1, 2, 8, 16, 32, aut_elem(a), aut_elem(b), aut_elem(c))
    check(len(closure(gen, mul)) == len(group))
    inv = {}
    for g in group:
        h = g
        while mul(h, g):
            h = mul(h, g)
        inv[g] = h
    t1 = comm(aut_elem(a), aut_elem(b))
    t2 = comm(aut_elem(a), aut_elem(c))
    phi = closure((4, 8, 16, 32, t1, t2), mul)
    check(len(phi) == 64)
    check(phi == closure([mul(g, g) for g in gen]
                         + [comm(g, h) for g, h in product(gen, repeat=2)], mul))
    check(all(mul(g, g) == 0 for g in phi))
    check(all(comm(g, h) in phi for g, h in product(gen, phi)))
    check(all(fourth(g) in phi for g in group))

    # Each U_f gives the same two-dimensional image in G/Phi(G).
    images = frozenset(mul(g, t) for g in (0, 1, 2, 3) for t in phi)
    lines = []
    for t in (t2, 0, mul(t1, t2)):
        u = closure((mul(1, t), 2, 16, 32, 4, 8), mul)
        check(all(comm(g, h) in u for g, h in product(gen, u)))
        check(frozenset(mul(g, z) for g, z in product(u, phi)) == images)
        fr = closure([mul(g, g) for g in u], mul)
        check(len(fr) == 2)
        lines.append(next(iter(fr - {0})))
    check(set(lines) == {4, 8, 12})
    check(all(comm(x, z) == 0 for x, z in product(gen, lines)))
    check(norm_product(0, lines, mul))
    # No elementary abelian subgroup can lift both x and y.
    lifts = []
    for x in (1, 2):
        coset = {mul(x, g) for g in phi}
        lifts.append([g for g in coset if mul(g, g) == 0])
    check(all(lifts) and all(comm(g, h) == 4 for g, h in product(*lifts)))
    print("Projector example: group order", len(group), "Frattini order", len(phi))
    print("Three normal subgroups, three central lines, complementary product zero.")
    print("Pairs of involution lifts with nontrivial commutator:", len(lifts[0]) * len(lifts[1]))


def residual_tests():
    # Cyclic cohomology on a binary plane with g(a,b)=(a+b,b).
    g = lambda v: v ^ ((v & 2) >> 1)
    kernel = {v for v in range(4) if v ^ g(v) == 0}
    image = {v ^ g(v) for v in range(4)}
    check(kernel == image == {0, 1})
    # For every character on an elementary abelian group, orthogonality
    # recovers an integral multiple of the delta function.
    cases = 0
    for r in range(8):
        n = 1 << r
        for u in range(n):
            total = sum((-1)**((u & l).bit_count()) for l in range(n))
            check(total == (n if not u else 0))
            cases += 1
    print("Transvection H^1 vanishes. Elementary abelian sum entries checked:", cases)
    # Independent readings on two basis elements detect a whole map.
    cases = 0
    for m in (1, 2, 4, 8):
        for d in (1, 2, 4, 8):
            if d > m:
                continue
            for values in product(range(m), repeat=4):
                small = [v * (m // d) % m for v in values]
                check((not any(small)) == all(v % d == 0 for v in values))
                cases += 1
    print("Two-column divisibility checks:", cases)


if __name__ == "__main__":
    groups_and_transfers()
    family()
    residual_tests()
    print("All finite tests passed.")
