"""Exact finite tests for fixedtop.tex. Python standard library only.

These test descent identities and consequences in explicit finite models.
No number-field existence assertion is decided by these computations.
"""
from itertools import product


def check(ok):
    if not ok:
        raise AssertionError("finite test failed")


def rank(rows):
    pivots = {}
    for x in rows:
        while x:
            m = x.bit_length() - 1
            if m not in pivots:
                pivots[m] = x
                break
            x ^= pivots[m]
    return len(pivots)


def plus(a, b):
    return tuple(x ^ y for x, y in zip(a, b))


def shapiro_test(group, mult, parity, subgroup, dim=2):
    # Explicit equations for Z^1(G, Hom(F2[G/H], M_N)).
    # G acts on M by a transvection to the power parity(g).
    # If M_N is just the invariant line, take dim=1.
    el = sorted(group)
    cosets = []
    for g in el:
        c = frozenset(mult(g, h) for h in subgroup)
        if c not in cosets:
            cosets.append(c)
    slots = range(len(cosets))
    gi = {(g, i): cosets.index(frozenset(mult(g, a) for a in cosets[i]))
          for g in el for i in slots}
    d = len(cosets) * dim
    trans = lambda g: int(dim == 2 and parity(g))
    # Coefficients represented as bitsets in a homogeneous linear system.
    def act(g, row):
        v = [0]*d
        for i in slots:
            a = i * dim
            b = gi[g, i] * dim
            v[b:b+dim] = row[a:a+dim]
            if trans(g):
                v[b] ^= row[a+1]
        return tuple(v)
    var = {g: tuple(1 << (i*d + j) for j in range(d))
           for i, g in enumerate(el)}
    eq, local, literal = [], [], []
    for g in el:
        for h in el:
            eq.extend(plus(plus(var[mult(g, h)], var[g]), act(g, var[h])))
        for i in slots:
            if gi[g, i] == i:
                block = var[g][dim*i:dim*(i+1)]
                local.extend(block[trans(g):])
                literal.extend(block)
    basis = tuple(1 << j for j in range(d))
    cobrank = rank(x for g in el for x in plus(act(g, basis), basis))
    n = len(group)*d
    # Compare dimensions of the two spaces. Every coboundary certainly
    # passes the local condition. Literal zero can be too restrictive.
    check(n - rank(eq + local) == cobrank)
    check(n - rank(eq) >= cobrank >= n - rank(eq + literal))
    if dim == 2 and any(trans(g) for g in el):
        equivariant_projection = False
        for alpha in product((2, 3), repeat=len(cosets)):
            v = tuple(b for a in alpha for b in (a & 1, a >> 1))
            if all(act(g, v) == v for g in el):
                equivariant_projection = True
                break
        check(equivariant_projection == (not any(trans(h) for h in subgroup)))
    return (n - rank(eq) > cobrank, n - rank(eq + literal) < cobrank)


def stabilizers():
    # Dihedral order eight. Test every transitive action and all four
    # homomorphisms to C2, including the trivial one.
    G = set(product(range(4), range(2)))
    def mul(g, h):
        return ((g[0]+(-1)**g[1]*h[0]) % 4, g[1] ^ h[1])
    cases = []
    for flag in product(range(2), repeat=len(G)):
        H = {g for g, b in zip(sorted(G), flag) if b}
        if H and all(mul(g, h) in H for g in H for h in H):
            for a, b in product(range(2), repeat=2):
                parity = lambda g: (g[0]*a + g[1]*b) % 2
                cases.append(shapiro_test(G, mul, parity, H))
            cases.append(shapiro_test(G, mul, lambda g: 0, H, 1))
    totals = (len(cases), sum(a for a, b in cases), sum(b for a, b in cases))
    check(totals[0] == 50 and min(totals) > 0)
    return totals


def spaces(n):
    z = frozenset({0})
    seen, work = {z}, [z]
    while work:
        W = work.pop()
        for v in set(range(1 << n)) - W:
            U = W | {x ^ v for x in W}
            if U not in seen:
                seen.add(U)
                work.append(U)
    return sorted(seen, key=lambda a: (len(a), sorted(a)))


def inv(f, U):
    return frozenset(i for i, x in enumerate(f) if x in U)


def closure():
    # In a binary four-space let g interchange the two planes.
    # A model extra endomorphism acts by the same nonscalar unipotent
    # map on each plane. Test two old groups with nonzero base kernels.
    maps = ((0, 1, 2, 3, 0, 1, 2, 3), (0, 5, 10, 15, 5, 0, 15, 10))
    g = lambda v: ((v & 3) << 2) | (v >> 2)
    u = lambda v: v ^ ((v & 10) >> 1)
    subspaces = spaces(4)
    check(len(subspaces) == 67)
    counts, pairs = [], 0
    for extra in (False, True):
        # Direct enumeration of all allowed kernels independently of
        # taking the proposed stable span.
        choices = [U for U in subspaces
                   if all(g(x) in U and (not extra or u(x) in U) for x in U)]
        known = {tuple(inv(f, U) for f in maps) for U in choices}
        found = set()
        for A, B in product(spaces(3), repeat=2):
            pairs += 1
            U = {0}
            for f, X in zip(maps, (A, B)):
                for x in X:
                    for z in (f[x], g(f[x])):
                        for y in ((z, u(z)) if extra else (z,)):
                            U |= {t ^ y for t in U}
            check(U in choices)
            minimum = tuple(inv(f, U) for f in maps)
            check(minimum in known)
            candidates = [(X, Y) for X, Y in known if A <= X and B <= Y]
            check(candidates and all(minimum[0] <= X and minimum[1] <= Y
                                     for X, Y in candidates))
            if minimum == (A, B):
                found.add(minimum)
        check(found == known)
        counts.append(len(known))
    check(counts[0] > counts[1])
    return pairs, counts


def degrees():
    hits = 0
    for c in range(6):
        w = 1 << c
        # Initial, successive halves, last. Cubic: 3 signs per D8
        # and two initial children for each of the subsequent layers.
        check(1 + sum(2**j for j in range(c)) + 2**c == 2*w)
        check(3 + 6*sum(4**j for j in range(c+1)) == 1+2*4**(c+1))
        for b, h in ((2*w, 4*w), (3, 4), (1+2*4**(c+1), 16*4**c)):
            for a in range(1, 13):
                cost = sum(w*b*h**j for j in range(a))
                check(cost == b*w*(h**a-1)//(h-1))
                if b == 3:
                    check(cost == w*(4**a-1))
                hits += 1
    return hits


def first_quadratic():
    # Keep the old comparison separate from the bound for exact kernels.
    # An empty batch contributes zero. The first step for each generator
    # is over k, even when the previous normal field has grown.
    cases = 0
    for length in range(5):
        for orders in product(range(1, 7), repeat=length):
            normal = 0
            raw = 0
            for a in orders:
                leaf = 1
                cost = 0
                for level in range(a):
                    cost += (3 if level else 1)*leaf
                    leaf *= (4 if level else 2)
                check((cost, leaf) == (2*4**(a-1)-1, 2*4**(a-1)))
                check(2**a-1 <= cost < 4**a-1)
                if a == 2:
                    check(2**cost == 128 and 2**(4**a-1) == 32768)
                normal += cost
                raw += 2**a-1
            check(raw <= normal == sum(2*4**(a-1)-1 for a in orders))
            cases += 1
    return cases


def main():
    cases, weak, strong = stabilizers()
    print("D8 action and coefficient tests:", cases)
    print("Cases where omitting stabilizer tests enlarges the space:", weak)
    print("Cases where literal vanishing discards coboundaries:", strong)
    pairs, counts = closure()
    print("Pairs of old subgroup prescriptions tested:", pairs)
    print("Attainable pairs before and after the extra endomorphism:", *counts)
    print("Degree recurrences:", degrees())
    print("Batches with quadratic first steps:", first_quadratic())
    print("All finite tests passed.")


if __name__ == "__main__":
    main()
