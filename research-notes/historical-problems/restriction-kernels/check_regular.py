#!/usr/bin/env python3
"""Small, independent integral-module checks for regular.tex, Theorem 2.

These are models of orders and their group actions. No realization as an
elliptic curve, global cohomology calculation or arithmetic proof is inferred.
Use python3 -I check_regular.py. No dependencies outside the standard library.
"""
from fractions import Fraction
from itertools import product

I = (1, 0, 0, 1)
D = (1, 0, 0, 0)
X = (0, 1, 0, 0)
Y = (0, 0, 1, 0)
U = (0, -1, 1, -1)  # primitive cube root on a cyclic basis
W = (0, -4, 1, 0)   # generator of the nonmaximal order Z[2i]


def mul(a, b):
    """Row-major 2 by 2 matrices."""
    e, f, g, h = a
    x, y, z, w = b
    return e*x+f*z, e*y+f*w, g*x+h*z, g*y+h*w


def act(a, v):
    e, f, g, h = a
    x, y = v
    return e*x+f*y, g*x+h*y


def scale(c, a):
    return tuple(c*x for x in a)


def add(a, b):
    return tuple(x+y for x, y in zip(a, b))


def mod(a, q):
    return tuple(x % q for x in a)


def det(a):
    x, y, z, w = a
    return x*w-y*z


def coordinates(a, basis):
    """Solve an overdetermined system over Q, requiring integral coordinates."""
    rows = [list(map(Fraction, r)) for r in zip(*basis, a)]
    for i in range(len(basis)):
        j = next(j for j in range(i, 4) if rows[j][i])
        rows[i], rows[j] = rows[j], rows[i]
        rows[i] = [x/rows[i][i] for x in rows[i]]
        for k in range(4):
            if k != i:
                rows[k] = [x-rows[k][i]*y for x, y in zip(rows[k], rows[i])]
    assert all(not any(row) for row in rows[len(basis):])
    assert all(row[-1].denominator == 1 for row in rows)
    return tuple(int(row[-1]) for row in rows[:len(basis)])


def elements(basis, q):
    for coeff in product(range(q), repeat=len(basis)):
        yield tuple(sum(x*y for x, y in zip(coeff, column))
                    for column in zip(*basis))


def constraints(basis, generators):
    """Linear equations for an arbitrary additive map on the abstract order.

    Coordinates in the lattice are computed before reducing at the prime.
    Each pair of unknowns is the target image of one abstract basis element.
    """
    for g in generators:
        for i, b in enumerate(basis):
            column = coordinates(mul(g, b), basis)
            for k in range(2):
                row = [0]*(2*len(basis))
                for j, coefficient in enumerate(column):
                    row[2*j+k] += coefficient
                for l in range(2):
                    row[2*i+l] -= g[2*k+l]
                yield tuple(row)


def solve(rows, p, depth):
    """Find every solution via exhaustive digit lifting, without evaluation."""
    d = len(rows[0])
    digits = list(product(range(p), repeat=d))
    values = [(0,)*d]
    q = 1
    for _ in range(depth):
        rhs = {}
        for v in values:
            key = tuple((-sum(a*b for a, b in zip(row, v)) // q) % p
                        for row in rows)
            rhs.setdefault(key, []).append(v)
        new = []
        for digit in digits:
            key = tuple(sum(a*b for a, b in zip(row, digit)) % p for row in rows)
            new.extend(add(v, scale(q, digit)) for v in rhs.get(key, ()))
        q *= p
        values = new
        yield q, set(values)

def check(name, p, rest, gens, cm=None, depth=4):
    basis = [I, *rest]
    assert all(det(g) % p != 0 for g in gens)
    assert all(len(coordinates(mul(a, b), basis)) == len(basis)
               for a, b in product(basis, repeat=2))
    # Here even the linear span of the displayed units and I is the order.
    span = {mod(g, p) for g in elements([coordinates(g, basis)
                                        for g in [I, *gens]], p)}
    assert len(span) == p**len(basis)
    comm = {a for a in product(range(p), repeat=4)
            if all(mod(mul(a, g), p) == mod(mul(g, a), p) for g in gens)}
    represented = {mod(g, p) for g in elements(basis, p)}
    hidden = p**len(basis) // len(represented)
    eqs = list(constraints(basis, gens))
    counts = []
    for q, maps in solve(eqs, p, depth):
        def images(v):
            return tuple(x % q for b in basis for x in act(b, v))
        # Construct only lifts through the columns or through the CM order.
        if cm is None:
            assert len(basis) == 4
            predicted = {images(v) for v in product(range(q), repeat=2)}
        else:
            assert len(basis) == 2
            assert all(mul(b, cm) == mul(cm, b) for b in basis)
            predicted = {tuple(x % q for b in basis
                               for x in act(a, act(b, (1, 0))))
                         for a in elements([I, cm], q)}
        assert maps == predicted and len(maps) == q*q
        assert {f[:2] for f in maps} == set(product(range(q), repeat=2))
        counts.append(len(maps))
    print(f"{name:28s} {p}   {len(comm):2d}         {hidden:2d}       {counts}")
    return len(comm), hidden


def check_universe():
    """Exhaust Corollary 7 on (C2)^2 times C2, with old group (C2)^2."""
    def span(values):
        out = {0}
        for v in values:
            out |= {w ^ v for w in out}
        return frozenset(out)

    def spaces(size):
        return sorted({span(i for i in range(size) if mask >> i & 1)
                       for mask in range(1 << size)}, key=lambda a: (len(a), sorted(a)))

    def flags(group):
        # On an elementary binary target, multiplication by a proper
        # index vanishes, and all conjugations here are trivial.
        for losses in product(target, repeat=len(group)-1):
            table = dict(zip(group, (*losses, target[0])))
            if all(table[h] <= table[j] for h in group for j in group if j <= h):
                yield table

    target = spaces(4)
    left, right, big = spaces(4), spaces(2), spaces(8)
    assert (len(left), len(right), len(big)) == (5, 2, 16)
    proj = {h: (frozenset(x & 3 for x in h), frozenset(x >> 2 for x in h)) for h in big}
    pairs = [(j, h) for h in big for j in big if j <= h]
    for j, h in pairs:
        for i in (0, 1):
            assert (len(h)//len(j)) % (len(proj[h][i])//len(proj[j][i])) == 0
    count = 0
    for a, b in product(flags(left), flags(right)):
        full = {h: span(a[x] | b[y]) for h, (x, y) in proj.items()}
        assert all(full[h] <= full[j] for j, h in pairs)
        for u, losses in a.items():
            assert full[frozenset(i for i in range(8) if i & 3 in u)] == losses
        for v, losses in b.items():
            assert full[frozenset(i for i in range(8) if i >> 2 in v)] == losses
        assert all(not any(full[h]) for h in big if proj[h] == (left[-1], right[-1]))
        count += 1
    assert count == (1+3*8+5**3)*5
    print(f"Checked {count} pairs of prescriptions at all {len(big)} product subgroups.")


if __name__ == "__main__":
    print("order                        p  #End(M)    #ker on M  #Hom for m=1,2,3,4")
    for p in (2, 3):
        pure = [scale(p, a) for a in (D, X, Y)]
        assert check("scalar reduction", p, pure, [add(I, a) for a in pure]) == (p**4, p**3)
        upper = [X, scale(p, D), scale(p, Y)]
        assert check("unipotent reduction", p, upper,
                     [add(I, a) for a in upper]) == (p**2, p**2)
        assert check("full matrix order", p, [D, X, Y],
                     [add(I, X), add(I, Y), mul(add(I, X), add(I, Y))]) == (p, 1)
    assert check("order-three reduction", 2, [U, scale(2, D), scale(2, X)],
                 [U, add(I, scale(2, D)), add(I, scale(2, X))]) == (4, 4)
    assert check("distinct characters", 3, [D, scale(3, X), scale(3, Y)],
                 [add(I, D), add(I, scale(3, X)), add(I, scale(3, Y))]) == (9, 9)
    for name, a in [("CM Eisenstein", U), ("CM nonmaximal", W)]:
        assert check(name, 2, [scale(2, a)], [add(I, scale(2, a))], cm=a) == (16, 2)
    print("All abstract additive maps checked through p^4 in ten models.")
    check_universe()
