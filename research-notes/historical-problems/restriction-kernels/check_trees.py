"""Small exact checks for trees.tex, using only the standard library.

The checks exercise the permutation actions, local tests and transfer
weights. They make no assertion about the existence of number fields.
"""
from functools import lru_cache
from itertools import product


def check(ok):
    if not ok:
        raise AssertionError("finite check failed")


def mul(g, h):
    return tuple(g[i] for i in h)


def closure(gens):
    one = tuple(range(len(next(iter(gens)))))
    seen, todo = {one}, [one]
    while todo:
        g = todo.pop()
        for h in gens:
            x = mul(g, h)
            if x not in seen:
                seen.add(x)
                todo.append(x)
    return frozenset(seen)


def subgroups(group):
    one = tuple(range(len(next(iter(group)))))
    trivial = frozenset({one})
    seen, todo = {trivial}, [trivial]
    while todo:
        h = todo.pop()
        for g in group - h:
            a = closure(h | {g})
            if a not in seen:
                seen.add(a)
                todo.append(a)
    return sorted(seen, key=lambda a: (len(a), sorted(a)))


def inv(g):
    return tuple(g.index(j) for j in range(len(g)))


def conj(g, h):
    return frozenset(mul(mul(g, u), inv(g)) for u in h)


@lru_cache(None)
def trees(depth):
    if not depth:
        return ((0,),)
    lower = trees(depth - 1)
    n = 1 << (depth - 1)
    return tuple(tuple(i + f*n for i in a) + tuple(i + (1-f)*n for i in b)
                 for a, b, f in product(lower, lower, range(2)))


def decorated():
    # c=r=1, index = 4*separate sign + 2*parent + last child.
    leaves = range(8)
    group = frozenset(tuple(4*((i//4) ^ bit) + t[i % 4] for i in leaves)
                      for t, bit in product(trees(2), range(2)))
    check(len(group) == 16)
    subgroup_list = subgroups(group)
    center = {g for g in group if all(mul(g, x) == mul(x, g) for x in group)}
    check(len(center) == 4 and all(len({g[i] for g in center}) == 4 for i in leaves))
    z = tuple(i ^ 1 for i in leaves)
    used = passed = 0
    for h in subgroup_list:
        parent = lambda g, i: (g[2*i] % 4) // 2
        fixed = [i for i in range(2) if all(parent(g, i) == i for g in h)]
        flip = {i: {g for g in h if g[2*i] % 2 == 1} for i in fixed}
        fixed_leaf = any(all(g[i] == i for g in h) for i in leaves)
        sign = any(g[0] >= 4 for g in h)
        for a in product(range(4), repeat=2):
            # Two independent bits of the final coefficient row.
            if any(a[parent(g, i)] != a[i] for i in range(2) for g in h):
                continue
            if sign and a[0] ^ a[1]:
                continue  # no signed lift with nonzero residue
            if z in h and any(a):
                continue  # no final jump
            if fixed == [0, 1] and flip[0] and flip[1] and z not in h and not sign:
                joint = flip[0] & flip[1]
                check(joint)
                for g in joint:
                    w = mul(g, z)
                    check(w not in h and all(w[i] == i for i in leaves))
                used += 1
                if a[0] != a[1]:
                    continue  # fails one of the local basis readings
            check(not (a[0] ^ a[1]) or fixed_leaf)
            passed += 1
    # In this small model flipping both with no separate sign gives
    # the diagonal. Test the nondiagonal case with four parents below.
    check(used == 0)
    return group, len(subgroup_list), passed


def pair_test():
    # Arbitrary binary flip subgroup at four fixed parents. In this
    # test there may be no fixed child even when z is outside H.
    p = frozenset(tuple(x ^ a for x in range(16)) for a in range(16))
    pairs = count = 0
    for h in subgroups(p):
        words = {g[0] for g in h}
        if 15 in words or not all(any((g >> i) & 1 for g in words) for i in range(4)):
            continue
        tests = []
        for i in range(4):
            for j in range(i):
                bits = (1 << i) | (1 << j)
                g = next(g for g in words if g & bits == bits)
                w = g ^ 15
                check(w not in words and not (w & bits))
                pairs += 1
                tests.append((i, j))
        for a in product(range(4), repeat=4):
            if all(a[i] == a[j] for i, j in tests):
                check(a[0] ^ a[1] ^ a[2] ^ a[3] == 0)
                count += 1
    check(count > 0)
    return pairs, count


def small_transfer(group):
    # The first separate flip, lifted to a pure permutation of the
    # second-stage roots, has order two and fixes neither type of mark.
    one = tuple(range(8))
    f = tuple(i ^ 4 for i in one)
    g = tuple(8*f[i//8] + i % 8 for i in range(64))
    check(f in group and mul(f, f) == one)
    minima = [min(len({i, a[i]}) for i in range(len(a))) for a in (f, g)]
    check(minima == [2, 2])
    check([(m*y) % 4 for m, y in zip(minima, (2, 1))] == [0, 2])
    # Commuting a root permutation with a supported suffix element can
    # send the original suffix to any letter, fixing the old prefix.
    seen = set()
    for a in group:
        h = tuple(a[i] if i < 8 else i for i in range(64))
        comm = mul(mul(g, h), mul(g, inv(h)))
        check(all(comm[i]//8 == i//8 for i in range(64)))
        seen.add(comm[0])
    check(seen == set(range(8)))
    return minima


def log2(n):
    check(n > 0 and n & (n-1) == 0)
    return n.bit_length() - 1


def cosets(p, d):
    return set(frozenset(mul(g, h) for h in d) for g in p)


def minimum_orders(p, subs, d, e):
    """Use actual permutations on the decorated leaf sets through e steps.

    The target has order 2**e. The output is the log of the order
    contributed at each subgroup, using the least orbit transfer.
    """
    m = log2(len(p))
    t = m - log2(len(d))
    check(t >= e > 0)
    # First refine all the way, so that binary prefix coordinates on
    # P/D_1 can be read directly. Later stages use one bit each.
    chain = [d]
    while chain[0] != p:
        w = chain[0]
        chain.insert(0, next(u for u in subs if w < u and len(u) == 2*len(w)))
    bits = {p: ()}
    for l in range(1, t + 1):
        next_bits = {}
        cs = cosets(p, chain[l])
        for old, prefix in bits.items():
            pair = sorted((c for c in cs if c <= old), key=lambda x: sorted(x))
            check(len(pair) == 2)
            for k, c in enumerate(pair):
                next_bits[c] = prefix + (k,)
        bits = next_bits
    encoded = {g: word for c, word in bits.items() for g in c}
    result = {j: 0 for j in subs}
    r = max(1, m - e)
    first = t - e + 1
    old_perm = None
    for i in range(1, e + 1):
        height = first + i - 1
        allbits = r + 1 + r + (i - 1)*3
        # The effective first prefix, then unaltered tree suffix and
        # sign bits, followed by two extra bits and a swap at each step.
        positions = list(range(first)) + [2*r + 3 + 3*l for l in range(i - 1)]
        check(len(positions) == height and max(positions) < allbits)
        N = 1 << allbits

        def image(g):
            move = {encoded[x][:height]: encoded[mul(g, x)][:height] for x in p}
            for h in range(height):
                prefix = {(a[:h], b[:h]) for a, b in move.items()}
                check(len(prefix) == 1 << h)
            out = []
            for v in range(N):
                word = tuple((v >> (allbits-u-1)) & 1 for u in positions)
                new = move[word]
                for pos, a, b in zip(positions, word, new):
                    v ^= (a ^ b) << (allbits-pos-1)
                out.append(v)
            return tuple(out)

        perm = {g: image(g) for g in p}
        for g, h in product(p, repeat=2):
            check(mul(perm[g], perm[h]) == perm[mul(g, h)])
        if old_perm is not None:
            check(all(perm[g][x]//8 == old_perm[g][x//8] for x in range(N) for g in p))
        old_perm = perm
        stabs = {frozenset(g for g in p if perm[g][x] == x) for x in range(N)}
        check(stabs == {conj(g, chain[height]) for g in p})
        for j in subs:
            least = min(len({perm[g][x] for g in j}) for x in range(N))
            check(least == min(len(j)//len(j & stab) for stab in stabs))
            result[j] = max(result[j], i - log2(least))
    return result


def universal(p):
    # All compatible diagrams with cyclic values contained in C_|P|.
    # The value records the exponent of the subgroup order.
    subs = subgroups(p)
    one = subs[0]
    m = log2(len(p))
    classes = sorted({min((conj(g, d) for g in p), key=lambda h: sorted(h))
                      for d in subs}, key=lambda h: (len(h), sorted(h)))
    orbit = {conj(g, h): i for i, h in enumerate(classes) for g in p}
    factors = {(d, e): minimum_orders(p, subs, d, e) for d in classes
               for e in range(1, m - log2(len(d)) + 1)}
    counts = [0]*(m + 1)
    for pattern in product(*(range(1 + m - log2(len(d))) for d in classes)):
        a = {j: pattern[orbit[j]] for j in subs}
        if not all(0 <= a[i] - a[j] <= log2(len(j)//len(i))
                   for i in subs for j in subs if i <= j):
            continue
        counts[a[one]] += 1
        actual = {j: 0 for j in subs}
        for e in range(1, a[one]+1):
            for h in classes:
                d = h if a[h] >= e else one
                terms = factors[d, e]
                for j in subs:
                    actual[j] = max(actual[j], terms[j])
        check(actual == a)
    return len(subs), len(factors), counts


def binary_v4(v4, rg):
    one = tuple(range(8))
    subs = subgroups(v4)
    center = {g for g in rg if all(mul(g, u) == mul(u, g) for u in rg)}
    # All maps to the explicit central flips. Select one per kernel.
    lifts = {}
    for a, b in product(center, repeat=2):
        f = {h: mul(a if h[0] & 1 else one, b if h[0] & 2 else one) for h in v4}
        check(all(mul(f[x], f[y]) == f[mul(x, y)] for x, y in product(v4, repeat=2)))
        lifts[frozenset(h for h in v4 if f[h] == one)] = f
    check(set(lifts) == set(subs))
    support = {h: [j for j in subs if any(all(lifts[h][g][p] == p for g in j)
                                         for p in range(8))] for h in subs}
    val = [frozenset(g[0] for g in u) for u in subs]
    count = 0
    for top in val:
        for lines in product([u for u in val if u <= top], repeat=3):
            a = dict(zip(subs, (top, *lines, frozenset({0}))))
            for j in subs:
                actual = {0}
                for h in subs:
                    if j in support[h]:
                        actual = {x ^ y for x in actual for y in a[h]}
                check(actual == a[j])
            count += 1
    check(count == 150)
    return count


if __name__ == "__main__":
    rg, ns, np = decorated()
    print("Height-two decorated group / subgroups / rows passing tests:", len(rg), ns, np)
    print("Four-parent tests / passing rows without fixed children:", *pair_test())
    print("Order-four counterexample, orbit minima:", *small_transfer(rg))
    v4 = frozenset(tuple(x ^ a for x in range(4)) for a in range(4))
    print("V4 diagrams with binary plane coefficients:", binary_v4(v4, rg))
    for name, group in (("V4", v4), ("D8", frozenset(trees(2))),
                        ("C8", closure({(1, 2, 3, 4, 5, 6, 7, 0)}))):
        print(name, "subgroups / tower actions / cyclic diagrams by top order:",
              *universal(group))
