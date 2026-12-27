"""Graph-only transversal checks. Python 3.10+ standard library.

The lower bound uses a subset of the induced odd cycles. Each selected
cycle is checked from scratch, so completeness of the enumeration does not
enter the proof. A recursive hitting-set search rules out a smaller set.
The upper bound uses a bipartiteness test on the complement of a witness.
"""
from collections import Counter
import json
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent


def indices(mask):
    while mask:
        bit = mask & -mask
        mask ^= bit
        yield bit.bit_length() - 1


def adjacency(n):
    faces = json.loads((HERE / f"{n}.json").read_text())
    if n == 48:
        seed = (HERE / 'lean' / 'Width' / 'Seed.lean').read_text(encoding="utf-8")
        data = seed.split("def F : MapData :=", 1)[1].split("def deleted", 1)[0]
        rows = [list(map(int, row.split(','))) for row in re.findall("⟨([^⟩]+)⟩", data)]
        assert rows == faces
        print("Lean input and 48.json agree.")
    adj = [0] * n
    for f in faces:
        assert len(set(f)) == len(f) == 4
        for u, v in zip(f, f[1:] + f[:1]):
            assert 0 <= u < n and 0 <= v < n and u != v
            adj[u] |= 1 << v
            adj[v] |= 1 << u
    return adj


def candidates(adj, limit):
    def grow(start, last, seen, forbidden, size):
        available = adj[last] & ~forbidden
        if size >= 3:
            if size % 2 == 0:
                for v in indices(available & adj[start]):
                    yield seen | (1 << v)
            available &= ~adj[start]
        if size + 1 < limit:
            for v in indices(available):
                block = forbidden | (1 << v)
                if last != start:
                    block |= adj[last]
                yield from grow(start, v, seen | (1 << v), block, size + 1)

    for s in range(len(adj)):
        yield from grow(s, s, 1 << s, (2 << s) - 1, 1)


def check_cycle(adj, mask):
    assert mask.bit_count() % 2
    pending = mask & -mask
    reached = 0
    while pending:
        bit = pending & -pending
        pending ^= bit
        reached |= bit
        nbrs = adj[bit.bit_length() - 1] & mask
        assert nbrs.bit_count() == 2
        pending |= nbrs & ~reached
    assert reached == mask


def bipartite(adj, removed):
    color = {}
    for u in range(len(adj)):
        if u in color or u in removed:
            continue
        queue = [u]
        color[u] = 0
        for x in queue:
            for y in indices(adj[x]):
                if y in removed:
                    continue
                if y in color and color[x] == color[y]:
                    return False
                if y not in color:
                    queue.append(y)
                    color[y] = 1 - color[x]
    return True


def verify(n, witness, limit):
    adj = adjacency(n)
    k = len(witness)
    assert bipartite(adj, witness)
    cycles = sorted(set(candidates(adj, limit)), key=lambda m: (m.bit_count(), m))
    contains = [0] * n
    for i, mask in enumerate(cycles):
        check_cycle(adj, mask)
        for v in indices(mask):
            contains[v] |= 1 << i
    counts = dict(Counter(m.bit_count() for m in cycles))
    nodes = 0

    def hit(active, budget):
        nonlocal nodes
        nodes += 1
        if not active:
            return True
        first = cycles[(active & -active).bit_length() - 1]
        # Every hitting set must choose at least one vertex of first.
        for v in indices(first):
            rest = active & ~contains[v]
            if not rest or (budget > 1 and hit(rest, budget - 1)):
                return True
        return False

    assert not hit((1 << len(cycles)) - 1, k - 1)
    print(f"n={n}  selected cycles by length={counts}  search nodes={nodes:,}")
    print(f"Minimum transversal size {k}, attained by {sorted(witness)}.")


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Enable assertions for these checks.")
    verify(48, {0, 1, 4, 16, 23, 25, 41}, 11)
    verify(63, {41, 3, 1, 0, 17, 16, 28, 29}, 13)
