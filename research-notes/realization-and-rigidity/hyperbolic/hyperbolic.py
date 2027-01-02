#!/usr/bin/env python3
"""Finite checks for Hyperbolic.tex. Uses only Python's standard library.

The checks test group matching, independent versus composed permutations,
mask subtraction over different characteristics, and warped metric formulas.
They do not certify spectral estimates or passages to a limit.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from math import acosh, asinh, cos, cosh, exp, hypot, sin, sinh, sqrt
from random import Random


def mat_mul(a, b):
    return tuple(tuple(sum(a[i][l] * b[l][j] for l in range(len(b)))
                       for j in range(len(b[0]))) for i in range(len(a)))


def mat_vec(a, x):
    return tuple(sum(y * t for y, t in zip(row, x)) for row in a)


def finite_blocks():
    # D4 acting by signed coordinate permutations.
    group = []
    for x, y in product((-1, 1), repeat=2):
        group.extend((((x, 0), (0, y)), ((0, x), (y, 0))))
    n = 3
    frame_list = list(product(group, repeat=n))
    reflections = [(((1, 0), (0, -1)), (3, 0), (0, 1)),
                   (((0, 1), (1, 0)), (2, 2), (1, -1)),
                   (((-1, 0), (0, -1)), (0, 0), (3, -2))]
    total_blocks = 0
    partitions = []
    for sigma, foot, normal in reflections:
        seen = set()
        partition = set()
        for frame in frame_list:
            if frame in seen:
                continue
            block = set()
            for word in product((0, 1), repeat=n):
                w = tuple(mat_mul(a, sigma) if b else a for a, b in zip(frame, word))
                block.add(w)
                for a, c, bit in zip(frame, w, word):
                    assert mat_vec(a, foot) == mat_vec(c, foot)
                    assert mat_vec(c, normal) == tuple((-1)**bit * t for t in mat_vec(a, normal))
            assert len(block) == 2**n and not seen.intersection(block)
            seen.update(block)
            partition.add(frozenset(block))
            total_blocks += 1
        assert seen == set(frame_list)
        partitions.append(partition)
    assert not (partitions[0] & partitions[1])
    print(f"D4: {len(frame_list)} common frames, {len(partitions)} partitions, {total_blocks} cube blocks")


def compose(left, right):
    return tuple(left[i] for i in right)


def inverse(p):
    q = [None] * len(p)
    for i, j in enumerate(p):
        q[j] = i
    return tuple(q)


def permute(p, values):
    return tuple(values[i] for i in inverse(p))


def count_groups():
    # Four folds, four bundles each. Each of four directed edges has
    # a different partition into pairs of folds (one partition reused).
    rng = Random(7003)
    bundle_count = 16
    identity = tuple(range(bundle_count))
    parents = (0, 1, 1, 2)
    partitions = (((0, 1), (2, 3)), ((0, 2), (1, 3)),
                  ((0, 3), (1, 2)), ((0, 1), (2, 3)))
    choices = {}
    for edge, groups in enumerate(partitions):
        for g, js in enumerate(groups):
            for bit in (0, 1):
                p = list(identity)
                for j in js:
                    ids = range(4*j, 4*j + 4)
                    p[4*j:4*j+4] = rng.sample(ids, 4)
                choices[edge, g, bit] = tuple(p)

    def permutations(bits):
        edges = []
        pages = [identity]
        for e, v in enumerate(parents):
            a = choices[e, 0, bits[2*e]]
            b = choices[e, 1, bits[2*e+1]]
            tau = compose(a, b)
            edges.append(tau)
            pages.append(compose(tau, pages[v]))
            assert compose(pages[-1], inverse(pages[v])) == tau
        return edges, pages

    summands = 0
    repeated = 0
    for _ in range(12):
        counts = tuple(rng.randrange(2) for _ in identity)
        by_counts = defaultdict(list)
        for bits in product((0, 1), repeat=8):
            edges, pages = permutations(bits)
            out = tuple(permute(p, counts) for p in pages)
            by_counts[out].append((bits, edges, pages))
        for out, group in by_counts.items():
            letters = {item[0] for item in group}
            projections = [sorted({bits[j] for bits in letters}) for j in range(8)]
            assert set(product(*projections)) == letters
            repeated += int(len(group) > 1)
            ref = group[0][-1]
            for bits, edges, pages in group:
                for e, v in enumerate(parents):
                    w = e+1
                    tau = compose(inverse(ref[w]), compose(edges[e], ref[v]))
                    assert permute(tau, counts) == counts
                    assert permute(compose(inverse(ref[w]), pages[w]), counts) == counts
                    assert all(i//4 == tau[i]//4 for i in identity)
                    assert permute(edges[e], out[v]) == out[w]
                summands += 1
    assert repeated > 0
    print(f"Edge letters: {summands} cases, {repeated} nonsingleton count groups, all factored")


def mask_check():
    # Two distinct paired words with different marginal types.
    rng = Random(3121)
    joint = (((0, 0), (1, 1)), ((0, 1), (0, 0)), ((0, 1), (1, 1)))
    fixed = (0, 1, 2, 2)
    tests, n, d = 2, 3, 2
    masks = range(2**(len(joint)*tests))
    positions = range(len(fixed))
    projections = [tuple(joint[c][a] for c in fixed) for a in range(2)]
    assert Counter(projections[0]) != Counter(projections[1])
    # Choose arbitrary words of the two marginal types; lift each separately.
    lifts = {}
    for end, mask in product((0, 1), masks):
        desired = rng.sample(projections[end], len(fixed))
        bins = defaultdict(list)
        for c in fixed:
            bins[joint[c][end]].append(c)
        word = [bins[symbol].pop() for symbol in desired]
        assert Counter(word) == Counter(fixed)
        lifts[end, mask] = word

    def flipped(mask, c):
        return mask ^ sum(1 << (a*len(joint) + c) for a in range(tests))

    def move(end, mask, pos):
        c = fixed[pos]
        dest = flipped(mask, c) if end else mask
        occ = fixed[:pos].count(c)
        target_pos = [j for j, value in enumerate(lifts[end, dest]) if value == c][occ]
        return dest, target_pos

    for end in (0, 1):
        assert {move(end, mask, pos) for mask, pos in product(masks, positions)} == set(product(masks, positions))

    count = 0
    for vertex, a in product(range(2**n), range(tests)):
        vals = {(end, bit): tuple(rng.randint(-6, 6) for _ in range(d))
                for end, bit in product((0, 1), repeat=2)}

        def target(c, i, j):
            return vals[0, joint[c][0][a]][i] * vals[1, joint[c][1][a]][j]

        def entry(q, i, j):
            return sum(((q >> (a*len(joint) + c)) & 1) * target(c, i, j)
                       for c in range(len(joint)))

        for mask, pos in product(masks, positions):
            c = fixed[pos]
            q, _ = move(0, mask, pos)
            qq, _ = move(1, mask, pos)
            sign = 2*((q >> (a*len(joint)+c)) & 1) - 1
            lhs = [[entry(q, i, j) for j in range(d)] + [int(i == j) for j in range(d)] for i in range(d)]
            rhs = [[int(i == j) for j in range(d)] for i in range(d)] + [
                    [-entry(qq, i, j) for j in range(d)] for i in range(d)]
            actual = mat_mul(lhs, rhs)
            for i, j in product(range(d), repeat=2):
                wanted = sign * target(c, i, j)
                assert actual[i][j] == wanted
                for p in (2, 3, 97):
                    assert actual[i][j] % p == wanted % p
            count += 1
    print(f"Masks: {count} matched matrices over Z, also checked modulo 2, 3, 97")


def geometry():
    # Exact hinge formula evaluated with analytic antiderivatives:
    # int_-1^u (u-s) cosh(s) ds and int_u^1 (s-u) cosh(s) ds.
    for i in range(101):
        u = -1 + 2*i/100
        lower = cosh(u) + (u+1)*sinh(1) - cosh(1)
        upper = cosh(u) + (1-u)*sinh(1) - cosh(1)
        j = exp(-1) + 0.5*(lower + upper)
        assert abs(j-cosh(u)) < 1e-14
    print("Cosh warp: 101 unsmoothed hinge identities")
    rng = Random(4922)
    for _ in range(500):
        u, v, s = [rng.uniform(-4, 4) for _ in range(3)]
        theta = rng.uniform(-0.2, 0.2)
        direct = hypot((u-s) - (v-s)*cos(theta), (v-s)*sin(theta))
        formula = hypot(cos(theta/2)*(u-v), 2*sin(theta/2)*((u+v)/2-s))
        assert abs(direct - formula) < 1e-14
    print("Line stages: 500 distance identities")
    # Hyperbolic geodesic with horizontal displacement (a, b) and
    # endpoints at height one. Sample equal steps in the new coordinate.
    a, b = 0.5, 0.7
    target = 2*asinh(hypot(a, b)/2)
    errors = []
    for nsteps in (4, 8, 16, 32, 64):
        total = 0.0
        for i in range(nsteps):
            z, zz = [sqrt(1 + (a*a+b*b)*t*(1-t)) for t in (i/nsteps, (i+1)/nsteps)]
            lengths = [acosh(1 + (((a+sgn*b)/nsteps)**2 + (z-zz)**2)/(2*z*zz)) for sgn in (-1, 1)]
            total += hypot(*lengths)/sqrt(2)
        errors.append(target-total)
    assert all(3.9 < x/y < 4.1 for x, y in zip(errors, errors[1:]))
    print("H3 geodesic, deficits for 4 through 64 equal steps:", " ".join(f"{e:.7g}" for e in errors))


def fermi_coordinates():
    # Keep all squared speeds, squared heights and logarithmic derivatives
    # rational. Choose a square number of repeats so the lift is rational.
    rng = Random(37)
    F = Fraction
    trials = 40
    max_dim = 0
    for _ in range(trials):
        d = rng.randint(1, 5)
        z = F(rng.randint(2, 8), 4)
        dz = F(rng.randint(-8, 8), 7)
        x = tuple(F(rng.randint(-12, 12), 4) for _ in range(d))
        v = tuple(F(rng.randint(-6, 6), 5) for _ in range(d))
        y = tuple(F(rng.randint(-16, 16), 5) for _ in range(d))
        w = F(rng.randint(2, 8), 4)
        k = 1 + int(2*max([abs(t)/z for t in x] + [abs(t)/w for t in y]))
        n = k*k
        horizontal = tuple(t/k for t in x) * n
        velocity = tuple(t/k for t in v) * n
        endpoint = tuple(t/k for t in y) * n
        assert all(2*abs(t) < z for t in horizontal)
        assert all(2*abs(t) < w for t in endpoint)
        max_dim = max(max_dim, len(horizontal)+1)
        # Exact preservation of the numerator in cosh(distance)-1.
        assert sum((a-b)**2 for a, b in zip(x, y)) == sum(
               (a-b)**2 for a, b in zip(horizontal, endpoint))
        zsq = z*z
        log_vel = dz/z
        coeff = F(1)
        g = F(0)
        for t, dt in zip(horizontal, velocity):
            assert 4*t*t < zsq  # |sinh(u_i)| < 1/2, in the cosh patch
            next_sq = zsq+t*t
            du_sq = (dt - t*log_vel)**2 / next_sq
            g += coeff*du_sq
            log_vel = (zsq*log_vel + t*dt) / next_sq
            coeff *= next_sq/zsq
            zsq = next_sq
        g += coeff*log_vel**2
        original = (sum(t*t for t in v)+dz*dz)/(z*z)
        assert g == original
    print(f"Fermi lift: {trials} exact rational distance and tangent tests, ambient dimensions up to {max_dim}")


if __name__ == "__main__":
    finite_blocks()
    count_groups()
    mask_check()
    geometry()
    fermi_coordinates()
