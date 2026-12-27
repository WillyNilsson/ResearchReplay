"""Reproduce the two nontrivial tables in the 48-vertex Lean certificate.

This optional script builds the height function by shortest paths and the
intersection certificate by binary Gaussian elimination. Neither algorithm
is part of the trusted proof. Lean checks the resulting equations directly.
"""
from pathlib import Path
import json
import re

HERE = Path(__file__).resolve().parent
FACES = json.loads((HERE / "48.json").read_text())
N = 48


def grid():
    adj = [set() for _ in range(N)]
    for face in FACES:
        for i, u in enumerate(face):
            for j, v in enumerate(face):
                if u != v:
                    adj[u].add((v, (i - j) % 2))
    word = 0
    for root in range(N):
        queue = [(root, 0)]
        dist = {queue[0]: 0}
        for u, s in queue:
            for v, t in adj[u]:
                state = (v, s ^ t)
                if state not in dist:
                    dist[state] = dist[u, s] + 1
                    queue.append(state)
        for v in range(N):
            h = 7 + dist[v, 0] - dist[v, 1]
            assert 0 <= h <= 14 and (root != v or h == 0)
            word |= h << (4 * (root * N + v))
    return word


def table():
    edges = sorted({tuple(sorted((u, v))) for face in FACES
                    for u, v in zip(face, face[1:] + face[:1])})
    m = len(edges)

    def var(i, x):
        # The lowest bit represents the constant term.
        return 1 << (1 + N * i + x)

    pivots = {}
    for i, (a, b) in enumerate(edges):
        for j, (x, y) in enumerate(edges):
            if a in (x, y) or b in (x, y):
                continue
            row = 1 ^ var(i, x) ^ var(i, y) ^ var(m + j, a) ^ var(m + j, b)
            while row and row.bit_length() in pivots:
                row ^= pivots[row.bit_length()]
            assert row != 1
            if row:
                pivots[row.bit_length()] = row
    state = 1
    for rank in sorted(pivots):
        if (state & pivots[rank]).bit_count() % 2:
            state |= 1 << (rank - 1)

    def entry(i):
        return (state >> (1 + N * i)) & ((1 << N) - 1)

    return [(u, v, entry(i), entry(m + i)) for i, (u, v) in enumerate(edges)]


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for these checks.")
    lean = (HERE / "lean" / "Width" / "Seed.lean").read_text(encoding="utf-8")
    grid_data = lean.split("def grid : Nat :=", 1)[1].split("def h", 1)[0].strip()
    assert grid() == int(grid_data, 16)
    table_data = lean.split("def table : List Entry :=", 1)[1]
    expected = [tuple(int(x, 0) for x in row.split(','))
                for row in re.findall("⟨([^⟩]+)⟩", table_data)]
    assert table() == expected
    print("Reproduced all 48 x 48 heights and both words for each of 94 edges.")
