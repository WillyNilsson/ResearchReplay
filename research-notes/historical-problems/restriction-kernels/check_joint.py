#!/usr/bin/env python3
"""Finite checks for joint.tex. Standard library only.

These are checks of group models and exact matrices. They do not prove
a prime estimate, a local-global statement or an existence theorem.
"""

from collections import Counter
from itertools import product


def check(condition):
    if not condition:
        raise AssertionError("finite identity failed")


def vectors(q, d):
    return tuple(product(range(q), repeat=d))


def plus(x, y, q):
    return tuple((a + b) % q for a, b in zip(x, y))


def action(s, x):
    return tuple((-a if b else a) % 3 for b, a in zip(s, x))


def multiply(g, h):
    # The group of affine permutations t -> a + (-1)^s t.
    a, s = g
    b, t = h
    return plus(a, action(s, b), 3), plus(s, t, 2)


def inverse(g):
    a, s = g
    return action(s, tuple(-x % 3 for x in a)), s


def prime_models():
    # Test the sum of Frobenius multiplicities on each abelian fiber.
    # Includes trivial and coupled sign actions and an abelian C3 factor.
    count = 0
    for d in (1, 2, 3):
        z, e = (0,) * d, (1,) * d
        signs = {(z,), (z, e), (z, (1,) + z[1:]), vectors(2, d)}
        for ss in sorted(signs):
            group = tuple(product(vectors(3, d), ss))
            fixed = tuple(i for i in range(d) if not any(s[i] for s in ss))

            def abelian(g):
                return g[1], tuple(g[0][i] for i in fixed)

            ab_size = len({abelian(g) for g in group})
            check(ab_size == len(ss) * 3 ** len(fixed))
            for sign in (1, 2):
                tau = ((sign,) * d, z)
                # A marked prime corresponds to one coset xC on which
                # x^{-1}g x equals tau. C has three elements.
                weights = Counter(multiply(multiply(x, tau), inverse(x))
                                  for x in group)
                for g in group:
                    check(weights[g] % 3 == 0)
                    if weights[g]:
                        check(abelian(g) == abelian(tau))
                        check(g[1] == z and all(g[0]))
                f = [g for g in group if abelian(g) == abelian(tau)]
                check(sum(weights[g] for g in f) == ab_size * len(f))
                count += 1
    print("Cyclic marking counts, including coupled signs:", count)


def planes():
    # The four lines of F3^2 model the four cubic subfields.
    forms = ((1, 0), (0, 1), (1, 1), (1, 2))
    hits = Counter()
    for a, b in vectors(3, 2):
        hit = tuple(i for i, (x, y) in enumerate(forms)
                    if (a*x + b*y) % 3 == 0)
        hits[hit] += 1
    check(hits[tuple(range(4))] == 1 and not hits[()])
    check(all(hits[i,] == 2 for i in range(4)))
    print("Four cubic planes, simultaneous three-cycles:",
          "0 for all four and 2 for each triple")


def inertia_models():
    nonzero = ((1, 0), (0, 1), (1, 1))

    def apply(g, v):
        a, s = g
        return nonzero[(a + (-1)**s * nonzero.index(v)) % 3]

    group = tuple(product(range(3), range(2)))
    counts = Counter()
    for g in group:
        fixed = {v for v in nonzero if apply(g, v) == v}
        counts[len(fixed)] += 1
        for ell in nonzero:
            check(sum((ell[0]*apply(g, v)[0] + ell[1]*apply(g, v)[1])
                      % 2 for v in nonzero) == 2)
    check(counts == {0: 2, 1: 3, 3: 1})
    for orbit in (group, tuple(g for g in group if g[1] == 0)):
        for ell in nonzero:
            functionals = Counter()
            for bits in vectors(2, len(orbit)):
                row = []
                for v in nonzero:
                    row.append(sum(bit * (ell[0]*apply(g, v)[0] +
                                          ell[1]*apply(g, v)[1])
                                   for g, bit in zip(orbit, bits)) % 2)
                check(sum(row) % 2 == 0)
                functionals[tuple(row)] += 1
            check(len(functionals) == 4)
            check(set(functionals.values()) == {2 ** (len(orbit)-2)})
    print("Nonzero inertia readings at identity, swap, cycle: 3, 1, 0")
    print("Moving rows span every binary functional for C3 and S3")


I = (1, 0, 0, 1)
U = (0, -1, 1, -1)  # multiplication by a primitive cube root
S = (1, -1, 0, -1)  # conjugation


def mat(a, b, q):
    e, f, g, h = a
    x, y, z, t = b
    return ((e*x + f*z) % q, (e*y + f*t) % q,
            (g*x + h*z) % q, (g*y + h*t) % q)


def red(a, q=2):
    return tuple(x % q for x in a)


def inv(a):
    x, y, z, t = a
    return (x*t - y*z) % 2 == 1


def sign(a):
    return 1 if red(a) in (I, red(U), mat(U, U, 2)) else -1


def intertwines(t, g, s, q):
    return mat(g, t, q) == tuple(s*x % q for x in mat(t, g, q))


def groups4():
    # Exhaust subgroups of GL2(Z/4) containing the fixed lifted C3.
    q = 4
    whole = [a for a in vectors(q, 4) if inv(a)]
    table = {(a, b): mat(a, b, q) for a in whole for b in whole}
    first = frozenset((I, red(U, q), mat(U, U, q)))
    queue, seen = [(first, (red(U, q),))], {first}
    for group, gens in queue:
        for a in whole:
            if a in group:
                continue
            generators = gens + (a,)
            points, used = list(group), set(group)
            for x in points:
                for y in generators:
                    z = table[x, y]
                    if z not in used:
                        used.add(z)
                        points.append(z)
            new = frozenset(used)
            if new not in seen:
                queue.append((new, generators))
                seen.add(new)
    for group, gens in queue:
        sym = any(sign(g) < 0 for g in group)
        commutative = all(table[g, h] == table[h, g]
                          for g in group for h in group)
        allowed = {red(t) for t in whole
                   if all(table[t, g] == table[g, t] for g in gens)}
        twisted = {red(t) for t in whole if all(
            intertwines(t, g, sign(g), q) for g in gens)}
        check(len(allowed) == (3 if commutative else 1))
        check(twisted == ({I} if sym else allowed))
    # A character nontrivial on the residual kernel cannot intertwine.
    tests = 0
    for g in whole:
        if red(g) == I:
            for t in whole:
                if mat(t, U, 2) == mat(U, t, 2):
                    check(not intertwines(t, g, -1, q))
                    tests += 1
    print("Subgroups containing the chosen lifted C3 mod 4:", len(seen))
    print("Excluded negative signs on residual-kernel pairs:", tests)


def levels():
    # Centralizing U is necessary for every case here. Matrices commuting
    # with U are precisely xI + yU, by applying them to the cyclic basis.
    checked = 0
    for d in range(2, 7):
        q = 2 ** d
        cartan = [tuple((a*x+b*y) % q for x, y in zip(I, U))
                  for a, b in vectors(q, 2) if a % 2 or b % 2]
        check(all(inv(t) and intertwines(t, U, 1, q) for t in cartan))
        if q <= 8:
            check(set(cartan) == {t for t in vectors(q, 4)
                                    if inv(t) and intertwines(t, U, 1, q)})
        for j in range(1, d+1):
            # The subgroup generated by U and G is abelian through
            # level j. Add S for the sign-twist comparison.
            g = (1, 2 ** j, 0, 1)
            allowed = [t for t in cartan if intertwines(t, g, 1, q)]
            untwisted = {red(t) for t in allowed}
            twisted = {red(t) for t in allowed
                       if intertwines(t, S, -1, q)}
            check(len(untwisted) == (3 if d <= j else 1))
            check(twisted == ({I} if d <= j+1 else set()))
            checked += 1
    print("Cyclic and sign-twist depth comparisons through 64:", checked)


def example():
    # Frengley, Theorem 1.3, first of the two level-32 examples.
    a, b = -3014658660, 150916472601529
    disc = -64*a**3 - 27*(1+4*b)**2
    check(disc == -(3**5)*(17**16)*(881**3))
    check((-48*a)**3 % disc != 0)  # nonintegral j
    check((a % 23, (4*b+1)*pow(4, -1, 23) % 23) == (8, 3))
    check(all((x**3+8*x+3) % 23 for x in range(23)))
    print("Frengley level-32 example: nonintegral j, S3 on two-torsion")


def main():
    planes()
    prime_models()
    inertia_models()
    groups4()
    levels()
    example()


if __name__ == "__main__":
    main()
