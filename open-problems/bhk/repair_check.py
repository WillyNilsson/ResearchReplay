"""Finite exact verification of the mixed-graph two-cluster mass identity.

Every edge i opens independently with probability w[i]/10. Vertices 0 and 1
are s and t. The graph admits both orientations and undirected parallel links.
Python 3 standard library.
"""
from collections import Counter
from itertools import product, combinations, permutations
from random import Random


def cluster(edges, root, active):
    reached = 1 << root
    group = 0
    while True:
        old = reached
        for i, (a, b, both) in enumerate(edges):
            if (active >> i) & 1 and (reached & (1 << a) or
                                     both and reached & (1 << b)):
                reached |= (1 << a) | (1 << b)
                group |= 1 << i
        if reached == old:
            return group, reached


def law(edges, w, roots):
    disabled = None if len(roots) == 2 else 1 - roots[0]
    idx = [j for j, (a, b, both) in enumerate(edges)
           if disabled != a and not (both and disabled == b)]
    result = Counter()
    for bits in product((False, True), repeat=len(idx)):
        mass, active = 1, 0
        for i, flag in zip(idx, bits):
            mass *= w[i] if flag else 10-w[i]
            active |= int(flag) << i
        state = tuple(cluster(edges, root, active) for root in roots)
        result[state] += mass
    den = 10**len(idx)
    assert sum(result.values()) == den
    return result, den


def compatible(x, y, keep):
    return not ((x[1] if x[0] or keep else 0) &
                (y[1] if y[0] or keep else 0))


def verify(edges, w):
    full, den = law(edges, w, [0, 1])
    one, u = law(edges, w, [0])
    two, v = law(edges, w, [1])
    both = [(i, a, b) for i, (a, b, shared) in enumerate(edges) if shared]
    count = 0
    for keep in (False, True):
        for x, y in full:
            if compatible(x, y, keep):
                assert (x,) in one and (y,) in two
        for (x,), (y,) in product(one, two):
            if not compatible(x, y, keep):
                continue
            numer = one[(x,)] * two[(y,)]
            denom = u*v
            for i, a, b in both:
                if {a, b} == {0, 1}:
                    numer *= 10-w[i]
                    denom *= 10
                elif min(a, b) >= 2:
                    endpoints = (1 << a) | (1 << b)
                    if endpoints & x[1] and endpoints & y[1]:
                        numer *= 10
                        denom *= 10-w[i]
            assert full[(x, y)]*denom == numer*den
            count += 1
    return count


if __name__ == '__main__':
    random = Random(2317)
    total = 0
    trials = 500
    for k in range(trials):
        n = random.randrange(3, 7)
        links = [(a, b, True) for a, b in combinations(range(n), 2)]
        arcs = [(a, b, False) for a, b in permutations(range(n), 2)]
        edges = random.choices(arcs+links, k=random.randrange(3, 10))
        if k == 0:
            edges = arcs[:6]+links[:3]
        w = [random.randrange(1, 10) for _ in edges]
        total += verify(edges, w)
    print(trials, "mixed graphs")
    print(total, "compatible pairs counting both root conventions")
    print("All pair mass identities passed over the rationals.")
