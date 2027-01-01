#!/usr/bin/env python3
"""Small, deterministic checks for incidence.tex. Run python3 -I check_incidence.py.

Only finite identities are checked. The analytic estimates require the proofs
in the manuscript. No input files or third-party packages are used.
"""

from collections import Counter
from itertools import combinations, product
from math import comb

COUNTS = Counter()


def check_sieve():
    """Lower truncation and the divisor inversion with auxiliary local factors."""
    for size in range(13):
        for cutoff in range(1, 13, 2):
            lower = sum((-1) ** i * comb(size, i) for i in range(cutoff + 1))
            assert lower <= int(size == 0)
            if cutoff >= size:
                assert lower == int(size == 0)
            COUNTS["Bonferroni"] += 1
    for exps in product(range(4), repeat=3):
        divs = list(product(*(range(e + 1) for e in exps)))
        # Count each formal coefficient separately, including repeated primes.
        coeffs = {}
        for divisor in divs:
            residual = tuple(a - b for a, b in zip(exps, divisor))
            coeffs[divisor] = sum(
                (-1) ** sum(e)
                for e in product(*(range(min(t, 1) + 1) for t in residual))
            )
        assert coeffs[exps] == 1 and sum(map(abs, coeffs.values())) == 1
        COUNTS["divisor inversion"] += 1


def check_eligibility():
    """Three free entries after dividing out the marked precision."""
    for p, a, b in ((2, 1, 0), (2, 2, 1), (2, 1, 2), (3, 1, 1),
                    (3, 2, 0), (5, 1, 0)):
        modulus = p ** (a + b)
        # One off-pivot coefficient of the prescribed v is necessarily a unit.
        for weights in ((1, 0, 0), (p, 1, 2), (1, p + 1, -3)):
            counts = Counter()
            for row in product(range(modulus), repeat=3):
                if any(t % p**b for t in row):
                    continue
                counts["divisible"] += 1
                value = sum(e * w for e, w in zip(row, weights))
                for c in range(b + 1):
                    counts[c] += int(value % p ** (a + c) == 0)
            assert counts["divisible"] * p ** (3 * b) == modulus ** 3
            for c in range(b + 1):
                assert counts[c] * p ** max(0, a + c - b) == counts["divisible"]
                COUNTS["marker eligibility"] += 1


def check_conic():
    for p in (3, 5, 7):
        triples = list(product(range(p), repeat=3))
        for normal in triples:
            if not any(normal) or next(e for e in normal if e) != 1:
                continue
            plane = [(a, b, c) for a, b, c in triples
                     if (a * normal[0] + b * normal[1] + c * normal[2]) % p == 0]
            zeros = sum((b * b - 4 * a * c) % p == 0 for a, b, c in plane)
            assert len(plane) == p**2
            assert zeros in (1, p, 2*p - 1) and zeros < len(plane)
            COUNTS["conic planes"] += 1


# Elements of D8 and S3 are affine maps t -> (-1)^j t + i modulo 4 and 3.
D8 = tuple(product(range(4), range(2)))
S3 = tuple(product(range(3), range(2)))
E = (0, 0)
ID = (E, E)


def affine(a, b, n):
    return ((a[0] + (-1)**a[1] * b[0]) % n, a[1] ^ b[1])


def mul(a, b):
    return affine(a[0], b[0], 4), affine(a[1], b[1], 3)


def inv(a):
    return tuple(((-(-1)**j * i) % n, j) for (i, j), n in zip(a, (4, 3)))


def cyclic(g):
    powers, z = [ID], g
    while z != ID:
        powers.append(z)
        z = mul(z, g)
        assert len(powers) <= 48
    return tuple(powers)


def orbit(H, z):
    return frozenset(mul(h, z) for h in H)


def partition(H, G):
    return frozenset(orbit(H, z) for z in G)


def check_s3():
    for i, j in S3:
        # The induced trace is 0 off the cyclic subgroup and otherwise
        # the sum of the two reciprocal nontrivial cubic characters.
        trace = 0 if j else (2 if i == 0 else -1)
        assert 1 + (-1)**j - trace == 3 * int(j == 0 and i != 0)
        COUNTS["three-cycle indicator"] += 1


def check_bits(k, selected):
    """Equality of both bit counts at each prescribed scalar product."""
    table = Counter()
    for b in product(range(2), repeat=k):
        table[sum(b) % 2, sum(b[i] for i in selected) % 2] += 1
    assert len(table) == 4 and set(table.values()) == {2 ** (k - 2)}
    COUNTS["conditional signs"] += 1


def check_orbits(model):
    # The last two cases are different C3 actions twisted by characters of D8.
    def keep(x, s):
        if model == "S3":
            return True
        if model == "C3":
            return s[1] == 0
        return s[1] == x[model] % 2

    G = tuple((x, s) for x in D8 for s in S3 if keep(x, s))
    assert all(mul(a, b) in G for a in G for b in G)
    kernel = tuple(z for z in G if z[0] == E)
    C = tuple(z for z in kernel if z[1][0] == 0)
    letters = partition(C, kernel)
    assert len(letters) == 3
    assert all(mul(z, inv(z)) == ID for z in G)

    for g in G:
        powers = cyclic(g)
        f = len({t[0] for t in powers})
        subgroup = powers[::f]
        orbits = {z: orbit(powers, z) for z in G}
        small = {z: orbit(subgroup, z) for z in G}
        # Images of all cosets of the decomposition subgroup on D8.
        branches = {t: frozenset(mul(t, u)[0] for u in powers) for t in G}
        lifts = [t for t in G if all(mul(mul(t, u), inv(t)) in C
                                      for u in subgroup)]
        if not lifts:
            assert len(subgroup) == 3
            COUNTS["silent Frobenius"] += 1
            continue
        assert len(subgroup) in (1, 2)
        assert {branches[t] for t in lifts} == set(branches.values())
        masks = {}
        for t in lifts:
            # One possible reading at one chosen W-prime.
            layer = {mul(inv(t), z) for z in kernel}
            big_slots = {orbits[z] for z in layer}
            assert len(big_slots) * len(subgroup) == len(kernel)
            for slot in big_slots:
                cut = slot & layer
                assert len(cut) == len(subgroup)
                assert {small[z] for z in cut} == {frozenset(cut)}
            branch = branches[t]
            if branch in masks:
                assert masks[branch] == big_slots
            else:
                assert all(big_slots.isdisjoint(u) for u in masks.values())
                masks[branch] = big_slots

            for omit in letters:
                chosen = {mul(inv(t), z) for z in kernel if z not in omit}
                picked_small = {small[z] for z in chosen}
                assert sum(len(s) for s in picked_small) == len(chosen)
                picked_big = Counter(orbits[next(iter(s))] for s in picked_small)
                assert set(picked_big.values()) == {1}
                assert len(picked_big) * 3 == len(big_slots) * 2
                assert set(picked_big) < big_slots
                COUNTS["translated reading masks"] += 1

                # H=<reflection> gives a nonnormal leaf when h lies in H.
                H = (E, (0, 1))
                if g[0] in H:
                    coords = {affine(y, inv(t)[0], 4) for y in H}
                    assert all(z[0] in coords for slot in big_slots for z in slot)
                    COUNTS["nonnormal leaf masks"] += 1
        # Disjointness for every pair of branches proves noncancellation
        # for every subset, including all branches at a split prime.
        assert len(masks) * f == len(D8)


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so that all assertions are enabled")
    check_sieve()
    check_eligibility()
    check_conic()
    check_s3()
    for k in (3, 6):
        for subset in combinations(range(k), 2 * k // 3):
            check_bits(k, subset)
    for model in ("S3", "C3", 0, 1):
        check_orbits(model)
    for key in sorted(COUNTS):
        print(f"{key}: {COUNTS[key]}")
    print("All finite checks passed.")


if __name__ == "__main__":
    main()
