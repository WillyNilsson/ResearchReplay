"""Finite checks for the graph and extension manuscript.

Only the Python standard library is needed. The computations check local
identities and a collection of finite examples. They do not prove the
type, cotype, extension, or superreflexivity results in the paper.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from random import Random


def forest_test(parent, data):
    """Exhaustive path packing oracle, then the greedy multiscale cuts."""
    vertices = range(len(parent))
    masks = [0]
    for v in vertices[1:]:
        masks.append(masks[parent[v]] | 1 << (v - 1))
    paths = [(u, v, masks[u] ^ masks[v],
              sum((x-y)**2 for x, y in zip(data[u], data[v])))
             for u, v in combinations(vertices, 2)]
    # dp[S] is the largest Hilbert sum of squares ending on covered edges S.
    dp = {0: 0}
    cuts = 0
    cases = 0
    for m in range(1, 2 * len(parent) + 1):
        previous = list(dp.items())
        for _, _, path, d2 in paths:
            for used, old in previous:
                if not used & path:
                    dp[used | path] = max(dp.get(used | path, 0), old + d2)
        if m & (m-1):
            continue
        budget = max(dp.values())
        pieces = [[v] for v in vertices]
        recorded, witnesses = 0, 0
        for child in reversed(vertices[1:]):
            root = parent[child]
            for z in pieces[child]:
                d2 = sum((x-y)**2 for x, y in zip(data[z], data[root]))
                if m * d2 > budget:
                    path = masks[z] ^ masks[root]
                    assert not path & witnesses
                    witnesses |= path
                    recorded |= 1 << (child-1)
                    break
            else:
                pieces[root].extend(pieces[child])
        assert recorded.bit_count() < m
        cuts |= recorded
        assert cuts.bit_count() <= 2*m
        for _, _, path, d2 in paths:
            if not path & cuts:
                assert m * d2 <= 4 * budget
        cases += 1
    return cases


def check_forests():
    count = 0
    for parents in product(*(range(v) for v in range(1, 7))):
        parent = (0,) + parents
        for kind in range(3):
            data = [((v % 3) * kind, ((v*v + parent[v]) % 5) * (kind == 2))
                    for v in range(7)]
            count += forest_test(parent, data)
    return count


def tree_test(r, mode, rng):
    """Continue back through the tree, sideways, or outward."""
    loads = Counter()
    count = 3**(2*r)
    for vertex in product(range(3), repeat=2*r):
        back = (r, 0, rng.randrange(r+1))[mode]
        new = vertex[:2*r-back]
        for j in range(r-back):
            new += (rng.randrange(3),)
        assert r <= len(new) <= 3*r
        assert new[:r] == vertex[:r]
        for j in range(1, len(new)+1):
            loads[new[:j]] += 1
    totals = Counter()
    for edge, load in loads.items():
        j = len(edge)
        assert load * 3**min(j, r) <= count
        totals[j] += load
    assert max(totals.values()) <= count
    assert sum(x*x for x in loads.values()) <= sum(
        count**2 // 3**min(j, r) for j in range(1, 3*r+1))
    return count


def check_trees():
    rng = Random(23)
    return sum(tree_test(r, mode, rng) for r in range(1, 6) for mode in range(3))


def check_signs():
    """A signed telescope across the two sides, including orientation flips."""
    # The central edge and six outer edges give seven sign coordinates.
    # An arbitrary scalar perturbation is allowed at each internal vertex.
    tested = 0
    for start in product((-1, 1), repeat=7):
        total = 0
        for signs in product((-1, 1), repeat=7):
            values = [x*y for x, y in zip(start, signs)]
            left = sum(values)
            right = left - 2*values[0]
            a = left + signs[3]*signs[4] + 2*signs[0]
            b = right - signs[0] + signs[1]
            flow = 3*(b-a)
            for i in range(1, 4):
                flow += a - (left-2*values[i])
                flow += (right-2*values[i+3]) - b
            total -= start[0]*signs[0]*flow
            tested += 1
        assert Fraction(total, 3 * 2**7) == 2
    return tested


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run Python without -O so assertions are enabled.")
    print("tree, array and scale combinations:", check_forests())
    print("paths with continuations:", check_trees())
    print("parity and sign pairs:", check_signs())
