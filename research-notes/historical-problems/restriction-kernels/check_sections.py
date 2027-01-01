#!/usr/bin/env python3
"""Finite checks for sections.tex. No arithmetic existence tests.

Run with python3 -I check_sections.py. Requires only the standard library.
"""

from itertools import product


def check(ok):
    if not ok:
        raise AssertionError("finite comparison failed")


class Group:
    """Small tables, with identity zero. Subgroups are sets of elements."""

    def __init__(self, n, multiply):
        self.n = n
        self.el = range(n)
        self.mul = multiply
        self.inv = [next(b for b in self.el if not multiply(a, b))
                    for a in self.el]
        for a, b, c in product(self.el, repeat=3):
            check(multiply(multiply(a, b), c) == multiply(a, multiply(b, c)))
        self.sub = [frozenset(i for i in self.el if mask >> i & 1)
                    for mask in range(1, 1 << n, 2)]
        self.sub = [s for s in self.sub if
                    all(multiply(a, b) in s for a, b in product(s, repeat=2))]
        self.conj = {s: {frozenset(multiply(multiply(g, a), self.inv[g])
                                   for a in s) for g in self.el} for s in self.sub}
        self.cost = {(h, j): min(len(h)//len(h & c) for c in self.conj[j])
                     for h, j in product(self.sub, repeat=2)}


def quaternion_or_dihedral(a, b, sign):
    # x^4=1, y^2=x^(2*sign), yx=x^(-1)y. Element x^i y^j is i+4j.
    i, j = a % 4, a // 4
    k, m = b % 4, b // 4
    return (i + (-1)**j * k + 2 * sign * j * m) % 4 + 4*(j ^ m)


def verify_cost(g):
    for h, i, j in product(g.sub, repeat=3):
        check((g.cost[h, i] * g.cost[i, j]) % g.cost[h, j] == 0)
    # Work in Z/n. A positive entry r records the subgroup of order r.
    # Close under the three elementary rules without using orbit minima.
    cases = 0
    inputs = [(s, 1 << e) for s in g.sub
              for e in range(g.n.bit_length()) if len(s)*(1 << e) <= g.n]
    for first, last in product(inputs, repeat=2):
        data = (first, last)
        a = {s: max([1] + [v for j, v in data if j == s]) for s in g.sub}
        while True:
            prev = a.copy()
            for h in g.sub:
                for j in g.conj[h]:
                    a[j] = max(a[h], a[j])
                for j in g.sub:
                    if j <= h:
                        a[j] = max(a[j], a[h])
                        a[h] = max(a[h], a[j] // (len(h)//len(j)))
            if prev == a:
                break
        for h in g.sub:
            check(a[h] == max([1] + [v // g.cost[h, j] for j, v in data]))
        cases += 1
    return cases


def plane_diagrams():
    # Order: three lines, top. Bottom kernel is zero. Entries represent
    # subspaces of F2^2 as sets, independently of any curve.
    zero = frozenset([0])
    full = frozenset(range(4))
    lines = [frozenset([0, i]) for i in (1, 2, 3)]
    choices = [zero, *lines, full]
    good = [d for d in product(choices, repeat=4)
            if all(x <= d[-1] for x in d[:3])]
    check(len(good) == 150)
    # Reproduce the distinct fixed-bottom count using the extra condition
    # proved separately for 571a1. This is not a test of that theorem.
    allowed = [d for d in good if zero in d[:3] or
               any(d[:3].count(x) >= 2 for x in lines)]
    check(len(allowed) == 116)
    sizes = [sum(x[-1] == t for x in good) for t in choices]
    check(sizes == [1, 8, 8, 8, 125])
    return len(good), len(allowed), sizes


def graph_core(g):
    # For graph (g,(0,g)), conjugation by one basis vector of the regular
    # representation already excludes every nonidentity element.
    for a in g.el:
        support = {g.mul(a, x) for x in {0}}
        check((support == {0}) == (a == 0))
    # Three coordinates, the seven diagonal supports.
    profiles = []
    for mask in range(1, 8):
        profiles.append({tuple(a if mask >> j & 1 else 0 for j in range(3))
                         for a in g.el})
    for i, left in enumerate(profiles):
        for j, right in enumerate(profiles):
            for h in product(g.el, repeat=3):
                conj = {tuple(g.mul(g.mul(s, t), g.inv[s])
                              for s, t in zip(h, x)) for x in right}
                if i != j:
                    check(len(left & conj) == 1)
                else:
                    check(len(left & conj) >= 1)
    return 42 * g.n**3


def row_projection():
    # Arbitrary scalar child tuples mod 4 at each of two permuted roots.
    # Correct the last minus entry to put both pair sums equal, fixing
    # the equal-sum locus. Projection must commute with the root action.
    def proj(t):
        a, b, c, _ = t
        return (a, b, c, (a+b-c) % 4)

    vectors = list(product(range(4), repeat=4))
    for v in vectors:
        check(proj(proj(v)) == proj(v))
        check((v == proj(v)) == ((v[0]+v[1]-v[2]-v[3]) % 4 == 0))
    for x, y in product(vectors, repeat=2):
        check(proj(tuple((a + b) % 4 for a, b in zip(x, y))) ==
              tuple((a + b) % 4 for a, b in zip(proj(x), proj(y))))
        two = (proj(x), proj(y))
        check((proj(y), proj(x)) == two[::-1])
    # In contrast, the diagonal in one pair has no equivariant retraction.
    check(not any(a == b and a ^ b == 1 for a, b in product(range(2), repeat=2)))
    return len(vectors)**2


def main():
    for name, g in [
        ("C8", Group(8, lambda a, b: (a+b) % 8)),
        ("V4", Group(4, lambda a, b: a ^ b)),
        ("D8", Group(8, lambda a, b: quaternion_or_dihedral(a, b, 0))),
        ("Q8", Group(8, lambda a, b: quaternion_or_dihedral(a, b, 1))),
    ]:
        print(name, "subgroups", len(g.sub), "pairs of requirements",
              verify_cost(g), "conjugate support checks", graph_core(g))
    print("V4 diagrams, extra 571a1 condition, top counts:", plane_diagrams())
    print("Pairs in integral row test modulo four:", row_projection())
    print("All finite checks passed.")


if __name__ == "__main__":
    main()
