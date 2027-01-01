#!/usr/bin/env python3
"""Exact finite illustrations for Kottwitz realizations and finite objects.

Uses Python >= 3.10 and SymPy. No remote data. None of the large structural
theorems (class field theory, gerbe descent, motivic conjectures) is tested.
"""
from fractions import Fraction
from itertools import permutations, product
from math import lcm, prod

from sympy import Matrix, ZZ, eye, zeros
from sympy.matrices.normalforms import smith_normal_form


def generated_group(generators):
    """Enumerate the signed permutations given by images of basis vectors."""
    unit = tuple(range(1, len(generators[0]) + 1))
    seen, todo = {unit}, [unit]
    while todo:
        g = todo.pop()
        for h in generators:
            gh = tuple(g[j - 1] if j > 0 else -g[-j - 1] for j in h)
            if gh not in seen:
                seen.add(gh)
                todo.append(gh)
    return frozenset(seen)


def action(g, kind):
    """Signed action on Z^n, with an optional fixed split coordinate a.

    For the glued lattice use 2 e_0, e_0+e_i as basis. In ambient coordinates
    it is the sublattice a == sum(b_i) mod 2. It need not split integrally.
    """
    extra = int(kind != "anisotropic")
    A = eye(len(g) + extra)
    for i, j in enumerate(g):
        A[extra + i, extra + i] = 0
    for i, j in enumerate(g):
        A[extra + abs(j) - 1, extra + i] = 1 if j > 0 else -1
        if kind == "glued" and j < 0:
            A[0, i + 1] = 1
    return A


def torsion(generators, further):
    """Elementary divisors > 1 in the quotient by g-1 and other columns."""
    d = generators[0].rows
    relations = Matrix.hstack(*(A - eye(d) for A in generators), further)
    diag = smith_normal_form(relations, domain=ZZ)
    return [abs(int(diag[i, i])) for i in range(d) if abs(diag[i, i]) > 1]


def check_lattices():
    count = 0
    for n in range(1, 5):
        e = tuple(range(1, n + 1))
        c = tuple(-i for i in e)
        shift = e[1:] + e[:1]
        swap = e[:2][::-1] + e[2:]
        flip = (-1,) + e[1:]
        two_flips = tuple(-i if i < 3 else i for i in e)
        seen = set()
        for generators in ([c], [c, shift], [c, shift, swap],
                           [c, shift, two_flips], [c, shift, swap, flip]):
            group = generated_group(generators)
            if group in seen:
                continue
            seen.add(group)
            for kind in ("anisotropic", "split", "glued"):
                gen = [action(g, kind) for g in generators]
                C = gen[0]
                I = eye(C.rows)
                N = sum((action(g, kind) for g in group), zeros(C.rows))
                # Gamma norm and the order-two norm have the same kernel.
                assert 2 * N == len(group) * (I + C)
                assert (C * C == I) and (I + C).rank() == int(kind != "anisotropic")
                for k in (0, 2, 4, 6, 8):
                    # Also divide by k times each pure anisotropic direction.
                    # Those are integral in the glued basis since k is even.
                    more = k * I[:, -n:]
                    if kind == "glued":
                        for j in range(n):
                            more[0, j] = -(k // 2)
                    assert N * more == zeros(C.rows, n)
                    local = torsion([C], more)
                    global_ = torsion(gen, more)
                    assert all(q == 2 for q in local + global_)
                    assert len(global_) <= len(local)
                    count += 1
    # Without the real fixed-space condition: rotation of the A2 lattice.
    R = Matrix([[0, -1], [1, -1]])
    assert R ** 3 == eye(2)
    assert eye(2) + R + R ** 2 == zeros(2)
    assert torsion([eye(2)], zeros(2)) == []
    assert torsion([R], zeros(2)) == [3]
    return count


def check_divisors():
    count = 0
    for d, e, m, a, b in product((1, 2, 3), (1, 2), range(-2, 4), range(-3, 5), range(-2, 5)):
        # Two conjugate pairs above p of local degrees d,d and e,e.
        # These are formal local data, not an assertion of realizability.
        degrees = (d, d, e, e)
        finite = (a, m * d - a, b, m * e - b)
        slopes = tuple(Fraction(v, r) for v, r in zip(finite, degrees))
        assert slopes[0] + slopes[1] == slopes[2] + slopes[3] == m
        assert sum(finite) - (d + e) * m == 0
        for refinements in ((1, 1, 3, 3), (2, 2, 6, 6), (6, 6, 1, 1)):
            total = 0
            for j, t in enumerate(refinements):
                # Extension of degree six. Each old place splits t times.
                rel = 6 // t
                coeff = rel * finite[j]
                assert Fraction(coeff, rel * degrees[j]) == slopes[j]
                total += t * coeff
            assert total - 6 * (d + e) * m == 0
            count += 1
    return count


def check_parity():
    count = missed = 0
    for r in range(1, 5):
        for parity, real, j in product((0, 1), product((0, 1), repeat=r), range(12)):
            # Local invariants of c-b in twelfths. Impose reciprocity
            # separately for c (the Kottwitz class) and b (the algebra).
            c = [6 * parity] * r + [(-6 * parity * r) % 12, 0]
            b = [6 * t for t in real] + [j, (-6 * sum(real) - j) % 12]
            assert sum(c) % 12 == sum(b) % 12 == 0
            diff = [Fraction(x - y, 12) for x, y in zip(c, b)]
            index = lcm(*(x.denominator for x in diff))
            finite_index = lcm(*(x.denominator for x in diff[-2:]))
            for a in range(1, 13):
                parity_ok = a % 2 == 0 or all(t == parity for t in real)
                assert (a % index == 0) == (a % finite_index == 0 and parity_ok)
                if a % finite_index == 0 and not parity_ok:
                    # Cancellation at several real places can hide a failure.
                    assert r >= 2
                    missed += 1
                count += 1
    assert missed > 0
    return count, missed


def check_inverse_limit():
    """Valuation quotients of multiplicative groups, with translated squares."""
    levels = 64
    bound = 10 ** 12
    count = 0
    for place in range(37):
        # x[n] = 2*x[n+1] + b[n,place] for integer valuations.
        b = [(n + place) % 2 for n in range(levels)]
        prefix = sum(t << i for i, t in enumerate(b))
        assert min(prefix, 2 ** levels - prefix) > bound
        # The infinite alternating binary expansion would be -1/3 or -2/3.
        assert (3 * prefix + 2 - (place % 2)) % (2 ** levels) == 0
        # Correct only places <= n at step n. This is a finite rational
        # change, realized by the product of those primes to these powers.
        g = [-t if place <= n else 0 for n, t in enumerate(b)]
        x = [0] * (levels + 1)
        for n in reversed(range(levels)):
            x[n] = 2 * x[n + 1] + b[n] + g[n]
        assert all(t == 0 for t in x[place:])
        for n in range(levels):
            assert x[n] - b[n] - g[n] == 2 * x[n + 1]
            count += 1
    return count


def check_orbits():
    count = 0
    for n in range(1, 6):
        group = tuple(permutations(range(n)))

        def invariant(x):
            return prod(sum((3 ** i) * x[j] for i, j in enumerate(g)) for g in group)

        for x in product((-1, 0, 1), repeat=n):
            val = invariant(x)
            assert bool(val) == any(x)
            assert val == invariant(x[::-1]) == invariant(x[1:] + x[:1])
            count += 1
    return count


def main():
    if not __debug__:
        raise SystemExit("Run without -O so that all assertions are enabled.")
    print("lattice quotients", check_lattices(), "(plus the order-three control)")
    print("refined divisors", check_divisors())
    tests, missed = check_parity()
    print("multiplicity tests", tests, "including", missed, "finite-only false positives")
    print("adjusted valuation equations", check_inverse_limit())
    print("finite orbit vectors", check_orbits())


if __name__ == "__main__":
    main()

