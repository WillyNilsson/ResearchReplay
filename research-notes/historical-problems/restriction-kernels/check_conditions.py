"""Finite checks for conditions.tex.  Run with python3 -I check_conditions.py.

The maps on E[2] are stored as functions on 00, 01, 10, 11.
This tests finite steps only.  It makes no claim to specialize a tree.
"""

from itertools import permutations, product, combinations

V = tuple(range(4))
M = tuple((0, a, b, a ^ b) for a, b in product(V, repeat=2))
G = tuple((0,) + pi for pi in permutations(V[1:]))
identity = V
zero = M[0]


def compose(g, h):
    return tuple(g[x] for x in h)


def subgroups():
    for k in range(1, 7):
        for h in combinations(G, k):
            if all(compose(a, b) in h for a in h for b in h):
                yield h


def cyclic_detection(h):
    total = invisible = 0
    coboundaries = {tuple(g[x] ^ x for g in h) for x in V}
    for values in product(V, repeat=len(h)):
        z = dict(zip(h, values))
        if z[identity] or any(z[compose(g, f)] != z[g] ^ g[z[f]]
                              for g in h for f in h):
            continue
        total += 1
        if all(z[g] in {g[x] ^ x for x in V} for g in h):
            invisible += 1
            assert values in coboundaries
    assert len(coboundaries) == invisible
    return total, invisible


def local_endomorphisms():
    groups = sorted(subgroups(), key=len)
    assert [len(h) for h in groups] == [1, 2, 2, 2, 3, 6]
    for h in groups:
        commuting = {a for a in M if all(compose(a, g) == compose(g, a) for g in h)}
        lines = [i for i in V[1:] if all(g[i] == i for g in h)]
        assert len(commuting) == {1: 16, 2: 4, 3: 4, 6: 2}[len(h)]
        for size in range(4):
            for tests in combinations(V[1:], size):
                ring = {a for a in commuting if all(a[t] in (0, t) for t in tests)}
                forced = (len(h) == 6 or (len(h) == 3 and size > 0) or
                          (len(h) == 2 and any(t not in lines for t in tests)) or
                          (len(h) == 1 and size == 3))
                assert (ring == {zero, identity}) == forced
        print("image order", len(h), "centralizer", len(commuting),
              "cocycles and cyclically trivial ones", cyclic_detection(h))
    u = next(g for g in G if compose(compose(g, g), g) == identity and g != identity)
    assert all(x ^ u[x] ^ u[u[x]] == 0 and u[x] != x for x in V[1:])
    print("All 48 subgroup and line tests passed. No CM-stable line.")


def tree_tests():
    # Test the augmentation coefficients under the binary tree group.
    # A zero row sum expresses independence of the choice of leaf origin.
    # Enumerate every row of endomorphisms at depths one and two.
    count = 0
    for n in (2, 4):
        perms = [tuple(i ^ bit for i in range(n)) for bit in (1, n // 2)]
        if n == 4:
            perms.append((1, 0, 2, 3))
        fixed = 0
        for row in product(M, repeat=n - 1):
            last = tuple(sum(a[x] & 1 for a in row) % 2 +
                         2 * (sum(a[x] >> 1 for a in row) % 2) for x in V)
            full = row + (last,)
            assert last in M
            invariant = all(full[j] == full[pi[j]] for pi in perms for j in range(n))
            assert invariant == (len(set(full)) == 1)
            fixed += invariant
            count += 1
        assert fixed == 16
    print(count, "augmentation rows checked")


def permuted_coordinates():
    # A nonsplit test. On a two-cycle of coordinates, a vector is zero
    # modulo Frobenius minus one iff its trace is zero after a full orbit.
    count = 0
    for h in G:
        square = compose(h, h)
        for n in (1, 2, 3, 4):
            image = {tuple(x[i] ^ h[x[i-1]] for i in range(n))
                     for x in product(V, repeat=n)}
            hn = identity
            for _ in range(n):
                hn = compose(hn, h)
            assert n != 2 or hn == square
            boundary = {x ^ hn[x] for x in V}
            for z in product(V, repeat=n):
                trace = 0
                for a in z:
                    trace = h[trace] ^ a
                assert (z in image) == (trace in boundary)
                count += 1
    print(count, "Frobenius and permuted-coordinate readings checked")


if __name__ == "__main__":
    local_endomorphisms()
    tree_tests()
    permuted_coordinates()
