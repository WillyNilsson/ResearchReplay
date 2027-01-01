"""Exact finite checks for wide.tex, using only the Python standard library.

These check the group actions, transfers and label formulas in small models.
They do not construct number fields or certify arithmetic existence.
"""
from functools import lru_cache
from itertools import product


def check(ok):
    if not ok:
        raise AssertionError("finite check failed")


def span(vectors):
    v = {0}
    for x in vectors:
        if x not in v:
            v.update({y ^ x for y in v})
    return frozenset(v)


@lru_cache(None)
def spaces(r):
    # Extend a subspace in the first r-1 coordinates by one last-bit coset.
    if r == 0:
        return (frozenset({0}),)
    old = spaces(r - 1)
    top = 1 << (r - 1)
    out = list(old)
    for u in old:
        seen = set()
        for x in range(top):
            if x not in seen:
                coset = {y ^ x for y in u}
                seen.update(coset)
                out.append(u | frozenset(t | top for t in coset))
    check(len(out) == len(set(out)))
    return tuple(out)


def filters(old, width):
    """Classify every intersection with the last quadratic field."""
    last = 1 << (old + width - 1)
    counts = [0] * 4
    for h in spaces(old + width):
        proj = {v & (last - 1) for v in h}
        if last in h:
            check(len(h) == 2 * len(proj))
            counts[0] += 1
        else:
            check(len(h) == len(proj))
            w = next((v for v in proj if v >> old), None)
            if w is not None:
                # The actual inertia is (g,e,1) and fixes the lower field.
                check((w | last) in (h | {x ^ last for x in h}))
                counts[1] += 1
            elif any(v & last for v in h):
                g = next(v ^ last for v in h if v & last)
                check(0 < g < (1 << old) and g not in h and g in proj)
                counts[2] += 1
            else:
                check(all(v < 1 << old for v in h))
                counts[3] += 1
    check(counts[3] == len(spaces(old)))
    return counts


def dot(x, y):
    return bin(x & y).count("1") % 2


def extend_basis(spanning, old=frozenset({0})):
    basis = []
    for v in sorted(spanning):
        if v not in old:
            basis.append(v)
            old = span(tuple(old) + (v,))
    return basis


def graph(diagram, p, floor):
    # Subgroups are binary subspaces. Lift generators of the successive
    # quotients, assigning each one a map with exactly the requested kernel.
    full = frozenset(range(1 << p))
    check(diagram[full] == {0})
    blocks = []
    for j in spaces(p):
        higher = span(x for h, val in diagram.items() if j < h for x in val)
        check(higher <= diagram[j])
        for x in extend_basis(diagram[j], higher):
            ann = [a for a in full if all(not dot(a, v) for v in j)]
            forms = extend_basis(ann)
            while len(forms) < floor:
                forms.append(forms[0])
            check(all(forms))
            values = [sum(dot(a, v) << i for i, a in enumerate(forms))
                      for v in range(1 << p)]
            check({v for v in full if values[v] == 0} == j)
            blocks.append((x, forms, values))
    # Place the graph over the neutral coordinates. Each neutral inertia
    # direction must have nonzero image, even for a nonfaithful map.
    if not blocks:
        blocks = [(0, [1] * floor, [v & 1 for v in range(1 << p)])]
    outside = [v for v in full if any(b[2][v] for b in blocks)]
    check(len(extend_basis(outside)) == p)
    for j in spaces(p):
        contrib = [(x, forms) for x, forms, vs in blocks if not any(vs[v] for v in j)]
        check(span(x for x, forms in contrib) == diagram[j])
        # Every contributing coordinate is nontrivial on the quotient.
        for _, forms in contrib:
            check(all(sum(dot(a, v) for v in full) == 2 ** (p-1)
                      and all(not dot(a, v) for v in j) for a in forms))
    return sum(len(b[1]) for b in blocks)


def diagrams(p, r):
    # All order reversing maps, including the zero map.
    sub = sorted(spaces(p), key=len, reverse=True)
    data = {sub[0]: frozenset({0})}
    result = []
    def visit(i):
        if i == len(sub):
            result.append(tuple(graph(data, p, d) for d in (2, 3)))
            return
        j = sub[i]
        required = span(x for h, val in data.items() if j < h for x in val)
        for val in spaces(r):
            if required <= val:
                data[j] = val
                visit(i + 1)
                del data[j]
    visit(1)
    return len(result), tuple(map(max, zip(*result)))


def norm_labels():
    # Finite point groups, with torsion, and a third label bit in Sha.
    # Check nP in n Lambda iff the difference can be removed by n-torsion.
    points = tuple(product(range(8), range(16)))
    def delta(p):
        return p[0] % 2 + 2 * (p[1] % 2)
    def mul(n, p):
        return n*p[0] % 8, n*p[1] % 16
    cases = 0
    for u in spaces(3):
        for n in (2, 4, 8, 16, 32):
            norm = {mul(n // 2, p) for p in points if delta(p) in u}
            twice = {mul(2, p) for p in norm}
            removable = {delta(p) for p in points if mul(n, p) == (0, 0)}
            allowed = {delta(p) for p in points if mul(n, p) in twice}
            check(span(list(u) + list(removable)) ==
                  {b ^ x for b in u for x in allowed})
            for p in points:
                check((mul(n, p) in twice) == any((delta(p) ^ b) in u
                                                 for b in removable))
                cases += 1
    return cases


def exact_trace():
    # A model with an order-two ambiguity. Twist coordinates are acted
    # on by the indicated signs. A rational point coordinate is invariant.
    n_cases = 0
    for d in (1, 2, 3):
        g = range(1 << d)
        for chars in product(range(1, 1 << d), repeat=3):
            # For each formal coordinate Q_i the trace sums its sign
            # over the group. For Z=(P-sum Q_i)/2 sum its translates
            # with integer coefficients, in a doubled lattice.
            for c in chars:
                check(sum(2*dot(c, v)-1 for v in g) == 0)
            for x, y, z in product(range(4), repeat=3):
                q = (x, y, z)
                start = 1
                p = (2 * start + sum(q)) % 4
                trace = sum(start + sum(w for w, c in zip(q, chars) if dot(c, v))
                            for v in g) % 4
                check(trace == (len(g) // 2) * p % 4)
                check((2 * (trace + 2) - len(g) * p) % 4 == 0)
                n_cases += 1
    return n_cases


def independent():
    # Model Selmer = free points + torsion + Sha, dimensions 2 + 1 + 2.
    count = 0
    for v in spaces(2):
        for a in spaces(2):
            for x, y in product(range(8), repeat=2):
                lifts = [p << 3 ^ (x if p & 1 else 0) ^ (y if p & 2 else 0)
                         for p in a]
                u = span(lifts + list(v))
                check({p >> 3 for p in u} == a)
                check({p & 3 for p in u if p < 8} == v)
                count += 1
    return count


if __name__ == "__main__":
    check(len(spaces(6)) == 2825)
    print("Subspace counts, no last jump / theta / chi / complete",
          [filters(6 - w, w) for w in range(2, 7)])
    r2, r3 = diagrams(2, 2), diagrams(3, 1)
    check(r2[0] == 150)
    print("Decreasing diagrams and maximum constructed ranks", r2, r3)
    print("Point tests with torsion", norm_labels())
    print("Trace calculations including repeated characters", exact_trace())
    print("Splittings of the binary label sequence", independent())
