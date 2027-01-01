#!/usr/bin/env python3
"""Finite checks for allfields.tex, the transfer of the marked classes.

Run python3 -I check_allfields.py. Only the standard library is needed.
The tests concern the group and coefficient calculations, not existence
of arithmetic realizations. Coefficients a + b*w use conjugation
w -> trace - w, with trace 0 and 1, including nonmaximal orders.
"""
from itertools import product, permutations


def plus(a, b):
    return a[0]+b[0], a[1]+b[1]


def total(values):
    out = (0, 0)
    for v in values:
        out = plus(out, v)
    return out


class Group:
    def __init__(self, elements, mul, character):
        self.elements = elements
        self.n = n = len(elements)
        self.g = range(n)
        self.product = {(i, j): elements.index(mul(a, b)) for i, a in enumerate(elements)
                        for j, b in enumerate(elements)}
        self.e = [character(a) for a in elements]
        assert all(self.prod(0, i) == i and self.prod(i, 0) == i for i in self.g)
        assert all(self.e[self.prod(i, j)] == self.e[i]^self.e[j] for i, j in self.product)
        self.inv = [next(j for j in self.g if not self.prod(i, j)) for i in self.g]
        for i, j, k in product(self.g, repeat=3):
            assert self.prod(i, self.prod(j, k)) == self.prod(self.prod(i, j), k)
        self.subs = [frozenset([0])]
        for h in self.subs:
            for a in self.g:
                s = h | {a}
                while True:
                    t = s | {self.prod(i, j) for i in s for j in s}
                    if s == t:
                        break
                    s = t
                if s not in self.subs:
                    self.subs.append(s)

    def prod(self, i, j):
        return self.product[i, j]

    def conjugate(self, h, g):
        return frozenset(self.prod(self.prod(g, i), self.inv[g]) for i in h)

    def act(self, i, a, trace):
        return (a[0]+trace*a[1], -a[1]) if self.e[i] else a

    def partition(self, j, h):
        """One representative of each JgH and each left coset of K in J."""
        unseen = set(self.g)
        data = []
        while unseen:
            g = min(unseen)
            k = j & self.conjugate(h, g)
            left = sorted({min(self.prod(x, z) for z in k) for x in j})
            words = [self.prod(self.prod(l, g), y) for l in left for y in h]
            assert len(k)*len(left) == len(j)
            assert len(words) == len(set(words)) and set(words) <= unseen
            unseen.difference_update(words)
            data.append((g, k, left))
        return data


def cyclic(n):
    return Group(list(range(n)), lambda i, j: (i+j) % n, lambda i: (i % 2) if n % 2 == 0 else 0)


def generalized(n, offset):
    # <r,s | r^n=1, s^2=r^offset, srs^-1=r^-1>
    elts = list(product(range(n), range(2)))
    def mul(x, y):
        return ((x[0]+(-1)**x[1]*y[0]+offset*x[1]*y[1]) % n, x[1]^y[1])
    return Group(elts, mul, lambda x: x[1])


def symmetric(n):
    elts = list(permutations(range(n)))
    def sign(x):
        return sum(x[i]>x[j] for i in range(n) for j in range(i+1, n)) % 2
    return Group(elts, lambda x, y: tuple(x[i] for i in y), sign)

def expand(G, j, h, parts, index, a, trace):
    """Compare N_J (a[index]) N_H with transfer in stages."""
    direct = [(0, 0)]*G.n
    for i in j:
        for y in h:
            at = G.prod(G.prod(i, index), y)
            direct[at] = plus(direct[at], G.act(i, a, trace))
    via = [None]*G.n
    for g, k, left in parts:
        moves = [i for i in j if G.prod(i, index) in {G.prod(g, y) for y in h}]
        if moves:
            assert len(moves) == len(k)
            moved = G.act(moves[0], a, trace)
            d = total(G.act(t, moved, trace) for t in k)
        else:
            d = (0, 0)
        assert all(G.act(t, d, trace) == d for t in k)
        for l in left:
            for y in h:
                at = G.prod(G.prod(l, g), y)
                assert via[at] is None
                via[at] = G.act(l, d, trace)
    assert direct == via
    return direct


def check_group(G, name):
    """Equality on an integral basis at every slot is exact."""
    tests = count = 0
    for j, h in product(G.subs, repeat=2):
        parts = G.partition(j, h)
        count += len(parts)
        for index, a, trace in product(G.g, [(1, 0), (0, 1)], (0, 1)):
            expand(G, j, h, parts, index, a, trace)
            tests += 1
    print(f"{name:4s}    {G.n:2d}       {len(G.subs):2d}       {count:5d}       {tests:6d}")

def exhaustive(G, modulus):
    # Test all sums, using full coset representatives as variables.
    labels = list(product(range(modulus), repeat=2))
    tested = zero = 0
    for h in G.subs:
        if len(h) != modulus:
            continue
        for j, trace in product(G.subs, (0, 1)):
            parts = G.partition(j, h)
            for raw in product(labels, repeat=len(parts)):
                totalrow = [(0, 0)]*G.n
                divisible = True
                for a, (g, k, _) in zip(raw, parts):
                    row = expand(G, j, h, parts, g, a, trace)
                    totalrow = [plus(x, y) for x, y in zip(totalrow, row)]
                    d = total(G.act(t, a, trace) for t in k)
                    if any(x % modulus for x in d):
                        divisible = False
                    else:
                        divided = tuple(x // modulus for x in d)
                        assert all(G.act(t, divided, trace) == divided for t in k)
                hidden = all(u % modulus == v % modulus == 0 for u, v in totalrow)
                assert hidden == divisible
                zero += int(hidden)
                tested += 1
    assert tested and zero and tested > zero
    return tested, zero


def check_precision():
    # A class fixed modulo two need not lift to a fixed integral element.
    G = cyclic(2)
    a = (0, 1)
    assert G.act(1, a, 0) != a and all(x % 2 == 0 for x in plus(G.act(1, a, 0), a))
    assert all(G.act(1, (i, j), 0) != (i, j) for i in range(-4, 5) for j in range(-5, 6, 2))
    # Coarsening from p^s to p^(s-1) would miss this nonzero coefficient at J=1.
    G = cyclic(4)
    j = frozenset([0])
    h = frozenset(G.g)
    raw = expand(G, j, h, G.partition(j, h), 0, (2, 0), 0)
    assert all(a % 2 == 0 for a, _ in raw) and any(a % 4 for a, _ in raw)


if __name__ == "__main__":
    cases = [("C2", cyclic(2)), ("C4", cyclic(4)), ("C8", cyclic(8)),
             ("V4", generalized(2, 0)), ("D8", generalized(4, 0)),
             ("Q8", generalized(4, 2)), ("S3", symmetric(3)), ("S4", symmetric(4))]
    print("group   order   subgroups   orbits   integral checks")
    for nm, group in cases:
        check_group(group, nm)
    runs = [exhaustive(group, m) for group, m in
            [(cyclic(4), 2), (cyclic(4), 4), (generalized(4, 2), 4),
             (generalized(4, 0), 2), (symmetric(3), 3)]]
    check_precision()
    print("Full trace coefficient tuples checked", sum(n for n, _ in runs))
    print("Of these, invisible tuples", sum(z for _, z in runs))
    print("Both precision pitfalls reproduced.")
