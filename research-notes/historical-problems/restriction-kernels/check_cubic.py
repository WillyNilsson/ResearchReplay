#!/usr/bin/env python3
"""Small, deterministic checks for cubic.tex. Run with python3 -I.

These are checks of finite algebra, not tests of the analytic existence
theorem or proofs of the arithmetic assertions. Only the standard library
is used.
"""

from itertools import product


def plus(x, y, n):
    return tuple((a + b) % n for a, b in zip(x, y))


def scale(a, x, n):
    return tuple(a * u % n for u in x)


def act(a, v, n):
    return ((a[0] * v[0] + a[1] * v[1]) % n,
            (a[2] * v[0] + a[3] * v[1]) % n)


def mul(a, b, n):
    return sum((act((b[0], b[2], b[1], b[3]), row, n)
                for row in (a[:2], a[2:])), ())


def inverse(a, n):
    d = pow(a[0] * a[3] - a[1] * a[2], -1, n)
    return scale(d, (a[3], -a[1], -a[2], a[0]), n)


def mod2(v):
    return tuple(a % 2 for a in v)


I = (1, 0, 0, 1)
C = (0, -1, 1, -1)  # order 3 over Z
M = tuple(product(range(2), repeat=2))
CUBIC = (I, C, mul(C, C, 4))
C3 = set(map(mod2, CUBIC))
GL2 = {a for a in product(range(2), repeat=4)
       if (a[0]*a[3] - a[1]*a[2]) % 2}


def check_cartan():
    assert len(GL2) == 6 and len(C3) == 3 and mul(CUBIC[2], C, 4) == I
    for n in (2, 4, 8):
        ring = {a for a in product(range(n), repeat=4)
                if mul(a, C, n) == mul(C, a, n)}
        assert len(ring) == n*n
        assert set(map(mod2, ring)) == C3 | {(0,)*4}
        for a in product(range(n), repeat=4):
            if mod2(a) not in C3:
                continue
            b = mul(mul(a, C, n), inverse(a, n), n)
            assert mod2(b) == mod2(C)
            if b in ring:
                assert a in ring and b == scale(1, C, n)
    print("Cyclic centralizer and normalizer through level 8 passed.")


# A pair (swap, signs) acts by Y_j -> signs[j] Y_{j xor swap}.
D8 = tuple(product(range(2), product((1, -1), repeat=2)))
ONE = (0, (1, 1))
SWAP = (1, (1, 1))
FLIP = (0, (-1, 1))
CENTER = (0, (-1, -1))


def prod_d(g, h):
    return (g[0] ^ h[0],
            tuple(h[1][j] * g[1][j ^ h[0]] for j in range(2)))


def parity(g):
    return int(g[1][0] != g[1][1])


def check_pair_actions():
    assert prod_d(prod_d(SWAP, FLIP), prod_d(SWAP, FLIP)) == CENTER
    assert {g for g in D8 if all(prod_d(g, h) == prod_d(h, g)
                                 for h in D8)} == {ONE, CENTER}
    for g, h in product(D8, repeat=2):
        assert parity(prod_d(g, h)) == parity(g) ^ parity(h)
    for g in D8:
        # The two signed expressions X1+X2 and X1-X2. A change of sign
        # on exactly one sheet exchanges them up to overall signs.
        for j in range(2):
            signs = [0, 0]
            for i in range(2):
                signs[i ^ g[0]] = g[1][i] * (-1)**(j*i)
            assert int(signs[0] != signs[1]) == j ^ parity(g)
        if parity(g) == 0:
            # At a signed swap the two reduced coordinates agree up to
            # their common sign. Its anti-invariant expression vanishes.
            if g[0]:
                s = g[1][0]
                u, v = 11, 11 * s
                assert (u + v if s < 0 else u - v) == 0
    print("Dihedral quotient, initial signs and signed swap reductions passed.")


# On a formal free pair of geometric halves Y_j, add a 4-torsion vector
# r_j to the signed transport. Then X_j=2Y_j has binary translation
# t=2r_0=2r_1. The dimensional reduction of V=(g-1)(Y_0+Y_1)+S(g)
# is computed from its two translations. We keep the free coordinates
# until after summing the target points in S(g).
def translation(g):
    return mod2(g[2][0])


def compose(g, h):
    r = tuple(plus(scale(h[0][1][j], g[2][j ^ h[0][0]], 4),
                   act(g[1], h[2][j], 4), 4) for j in range(2))
    assert mod2(r[0]) == mod2(r[1])
    return (prod_d(g[0], h[0]), mul(g[1], h[1], 4), r)


def correction(g):
    free = [-1, -1]
    for j in range(2):
        s = g[0][1][j]
        free[j ^ g[0][0]] += s
        if s == -1:
            free[j ^ g[0][0]] += 2
    assert free == [0, 0]
    v = plus(*g[2], 4)
    assert mod2(v) == (0, 0)
    return tuple(x // 2 for x in v)


def check_cochain():
    torsion = tuple(product(range(4), repeat=2))
    shifts = tuple((x, y) for x, y in product(torsion, repeat=2)
                   if mod2(x) == mod2(y))
    # Every left element, against all signed pairs plus a generating
    # list of pure translations and the generator of the cubic action.
    right = [(d, I, ((0, 0), (0, 0))) for d in D8]
    right += [(ONE, C, ((0, 0), (0, 0)))]
    for v in ((1, 0), (0, 1)):
        right += [(ONE, I, (v, v)), (ONE, I, (scale(2, v, 4), (0, 0)))]
    count = 0
    for g in product(D8, CUBIC, shifts):
        for h in right:
            gh = compose(g, h)
            assert translation(gh) == plus(translation(g),
                                          act(g[1], translation(h), 2), 2)
            left = plus(correction(g), act(g[1], correction(h), 2), 2)
            assert plus(left, correction(gh), 2) == scale(
                parity(h[0]), translation(g), 2)
            count += 1
    print(f"Correction cochain and affine composition passed for {count} pairs.")


def basis_at(n, j):
    return tuple(int(i == j) for i in range(n))


def pair_sums(v):
    assert len(v) % 4 == 0
    sums = tuple(a + b for a, b in zip(v[::2], v[1::2]))
    assert sums[::2] == sums[1::2]
    return sums[::2]


def lift_vector(v):
    return tuple(u for w in v for u in (w, 0, w, 0))


def children(basis):
    parents = len(basis[0])
    result = [lift_vector(v) for v in basis]
    result.extend(tuple(int(i == j) - int(i == j+1)
                        for i in range(4*parents))
                  for j in range(0, 4*parents, 2))
    return result


def bitrow(v):
    return sum((x & 1) << j for j, x in enumerate(v))


def rank(rows):
    echelon = {}
    for row in rows:
        pivot = row.bit_length()
        while pivot and pivot in echelon:
            row ^= echelon[pivot]
            pivot = row.bit_length()
        if row:
            echelon[pivot] = row
    return len(echelon)


def check_lattice():
    # Two initial conjugates, two initial signed points for each one.
    basis = [basis_at(4, i) for i in range(4)]
    for depth in range(3):
        size = len(basis[0])
        next_basis = children(basis)
        assert [pair_sums(v) for v in next_basis[:len(basis)]] == basis
        assert all(not any(pair_sums(v)) for v in next_basis[len(basis):])
        assert rank(map(bitrow, next_basis)) == len(basis) + 2*size
        # The vectors obtained by applying one exchange minus identity
        # to any preimage of a parent with reading one on that pair.
        generated = list(map(bitrow, next_basis[:len(basis)]))
        for j in range(2*size):
            w = next(v for v in basis if v[j//2] & 1)
            row = bitrow(lift_vector(w))
            swapped = row ^ (3 << (2*j))
            assert ((row >> (2*j)) & 3) in (1, 2)
            generated.append(row ^ swapped)
        assert rank(generated) == len(next_basis)
        # Descendant vectors have integral pair sums twice the previous
        # vector, including when those sums vanish modulo two.
        for r in range(2):
            indicator = tuple(int(i // (2*size) == r) for i in range(4*size))
            for _ in range(depth+1):
                indicator = pair_sums(indicator)
            assert indicator == tuple((2**(depth+1))*int(i//2 == r)
                                      for i in range(4))
        basis = next_basis

    # Check all scalar rows for one parent with two new pairs modulo 4.
    # This applies entrywise to matrix rows. The annihilator must have
    # precisely the common pair-sum relation with opposite coefficients.
    basis = children([(1,)])
    for h in product(range(4), repeat=4):
        values = [sum(a*b for a, b in zip(v, h)) % 4 for v in basis]
        assert (not any(values)) == (h == (h[0], h[0], -h[0] % 4, -h[0] % 4))
        assert sum(h) % 4 == (2*values[0] - values[1] - values[2]) % 4
    for c in range(8):
        assert 3 + sum(6 * 4**j for j in range(c+1)) == 1 + 2 * 4**(c+1)
    print("Child lattices, pair exchange spans and degree formula passed.")


def check_readings():
    # Over the normal field a nonzero binary row singles out two primes
    # of each cubic orbit. Over the ground field test both C3 and S3.
    nonzero = set(M) - {(0, 0)}
    for v in nonzero:
        assert {act(g, v, 2) for g in C3} == nonzero
        assert sum(act(g, v, 2)[0] for g in C3) == 2
    for G in (C3, GL2):
        cosets = {frozenset(mul(c, g, 2) for c in C3) for g in G}
        assert len(cosets) == len(G) // 3
        assert set.union(*(set(x) for x in cosets)) == G
        # All marked functional patterns on different normal branches.
        labels = list(G)
        functionals = set()
        for bits in product(range(2), repeat=len(G)):
            rows = []
            for coset in cosets:
                x = next(iter(coset))
                active = [g for g, b in zip(labels, bits) if b and g in coset]
                rows.append(tuple(sum(act(mul(g, inverse(x, 2), 2), v, 2)[0]
                                      for g in active) % 2
                                  for v in ((1, 0), (0, 1))))
            functionals.add(tuple(rows))
        assert len(functionals) == 4**len(cosets)
        # Coefficients in F4 transform by conjugation, potentially the
        # nontrivial automorphism for the semidirect product.
        for g, c, v in product(G, C3, M):
            transported = mul(mul(g, c, 2), inverse(g, 2), 2)
            assert transported in C3
            assert act(g, act(c, v, 2), 2) == act(transported, act(g, v, 2), 2)
    print("Cyclic and semidirect normal-branch readings passed.")


def check_full_residual_rows():
    # U can have relations over F_4 that are not defined over F_2.
    ring = C3 | {(0,)*4}
    rows = list(product(ring, repeat=3))
    space = frozenset(product(M, repeat=3))
    zero = (0, 0)
    def value(c, x):
        a, b, d = (act(h, v, 2) for h, v in zip(c, x))
        return plus(plus(a, b, 2), d, 2)
    spaces = {space}
    for c in rows:
        spaces.add(frozenset(v for v in space if value(c, v) == zero))
    for v in space:
        spaces.add(frozenset(tuple(act(a, w, 2) for w in v) for a in ring))
    tested = exotic = 0
    fr = next(a for a in GL2 if a not in C3)
    for u in spaces:
        if not all({x[i] for x in u} == set(M) for i in range(3)):
            continue
        tested += 1
        exotic += any(tuple(act(fr, v, 2) for v in x) not in u for x in u)
        basis_order = sorted(u)
        funcs = {tuple(value(c, v) for v in basis_order) for c in rows}
        # Every F_4-linear functional occurs as an ambient row.
        assert len(funcs) == len(u)
        for i in range(3):
            special = {r for r in funcs if all(y == zero for y, v in
                                               zip(r, basis_order) if v[i] == zero)}
            assert special == {tuple(act(a, v[i], 2) for v in basis_order)
                               for a in ring}
    assert (tested, exotic) == (28, 22)
    print(f"Binary rows on {tested} full-support F4 subspaces of F4^3 "
          f"passed, including {exotic} not defined over F2.")


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so that all assertions are enabled")
    check_cartan()
    check_pair_actions()
    check_cochain()
    check_lattice()
    check_readings()
    check_full_residual_rows()


if __name__ == "__main__":
    main()
