"""Reproduce the width construction and check the two stand-alone maps.

Python 3.10+ standard library. Run without -O. A map is a list of cyclic
face boundaries. The checker uses only that list, never the seed wiring.
"""
from collections import Counter, defaultdict, deque
from itertools import combinations
from pathlib import Path
import argparse
import json

HERE = Path(__file__).resolve().parent
SWAPS = [
    10, 9, 11, 10, 9, 8, 7, 8, 9, 11, 10, 12, 11,
    10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 6, 5, 7,
    6, 5, 4, 3, 2, 4, 3, 5, 4, 7, 6, 5, 6,
    7, 8, 9, 8, 7, 6, 5, 4, 3, 10, 9, 8, 7,
    6, 5, 4, 11, 12, 11, 10, 9, 8, 7, 6, 5, 10,
    9, 8, 7, 6, 11, 10, 9, 8, 7, 8, 9, 11, 10,
]
PAIRS = [(1279, 3583, 1535), (7934, 8182, 8190), (6191, 4135, 4143)]
CYCLE = [6149, 6144, 4095, 3327, 2239, 6207, 6183]


def edges(w):
    return zip(w, w[1:] + w[:1])


def masks(n, swaps):
    """The first wire has bit 0. Infinity toggles the n low bits."""
    order = [1 << i for i in range(n)]
    start = order.copy()
    row = [(1 << i) - 1 for i in range(n + 1)]
    chambers = set(row)
    for i in swaps:
        assert 1 <= i < n and order[i - 1] < order[i]
        row[i] ^= order[i - 1] ^ order[i]
        assert row[i] not in chambers
        chambers.add(row[i])
        order[i - 1], order[i] = order[i], order[i - 1]
    assert order == start[::-1] and len(chambers) == 1 + n * (n + 1) // 2
    return chambers


def triple(swaps, r):
    """Replace the wire initially at position r by three. Number from 1."""
    assert r % 2 == 1
    out = [r + 1, r, r + 1]  # 212 seen from the black side
    j = r
    for i in swaps:
        if i < j - 1:
            out.append(i)
        elif i == j - 1:
            out.extend((i, i + 1, i + 2))
            j -= 1
        elif i == j:
            out.extend((i + 2, i + 1, i))
            j += 1
        else:
            out.append(i + 2)
    return out


def stretch(x, r):
    low = x & ((1 << (r - 1)) - 1)
    return low | ((x - low) << 2) | (((x >> (r - 1)) & 1) * (3 << (r - 1)))


def ordered_incidence(chambers, n):
    directions = [1 << i for i in range(n)] + [(1 << n) - 1]
    incidence = {}
    for c in sorted(chambers):
        around = sorted(c ^ bit for bit in directions if c ^ bit in chambers)
        # The two consecutive sides meet at a crossing. Its fourth mask is
        # the xor of the three known masks.
        link = {x: [y for y in around if y != x and c ^ x ^ y in chambers]
                for x in around}
        assert all(len(L) == 2 for L in link.values())
        walk = [around[0], link[around[0]][0]]
        while True:
            x, y = walk[-2:]
            z, = [v for v in link[y] if v != x]
            if z == walk[0]:
                break
            assert z not in walk
            walk.append(z)
        assert sorted(walk) == around
        incidence[c] = walk
    return incidence


def build(k):
    assert k >= 7
    n, r, swaps, pairs = 13, 1, SWAPS, PAIRS
    for _ in range(k - 7):
        swaps = triple(swaps, r)
        pairs = [tuple(stretch(x, r) for x in t) for t in pairs]
        n += 2
        r += 2
    cells = masks(n, swaps)
    around = ordered_incidence(cells, n)
    white = {x for x in cells if x.bit_count() % 2}
    exceptional = (1 << r) - 1
    assert {w for w in white if len(around[w]) == 3} == {
        t for a, b, _ in pairs for t in (a, b)}
    assert len(around[exceptional]) == 4 + 2 * (k - 7)
    assert all(len(around[w]) in (3, 4) for w in white - {exceptional})
    if k == 7:
        assert len(white) == 47 and len(cells) == 92
        assert not {v for _, _, v in pairs}.intersection(CYCLE)
        edge_set = {frozenset(e) for w in white for e in edges(around[w])}
        assert all(frozenset(e) in edge_set for e in edges(CYCLE))
    # For every original white corner, record its replacements separately.
    at = {(w, b): [b] for w in white for b in around[w]}
    for h, (a, b, v) in enumerate(pairs):
        q = around[v]
        i, j = sorted((q.index(a), q.index(b)))
        new = (1 << n) + h
        for w in q[i + 1:j]:
            at[w, v] = [new]
        for w, toward in [(q[i], q[i + 1]), (q[j], q[j - 1])]:
            u = v ^ w ^ toward
            f = around[w]
            at[w, v] = [new, v] if f[f.index(v) - 1] == u else [v, new]
    faces = []
    for w in sorted(white):
        f = [y for v in around[w] for y in at[w, v]]
        assert len(f) % 2 == 0 and len(set(f)) == len(f)
        if len(f) == 4:
            faces.append(f)
            continue
        assert w == exceptional and f[-1] == pairs[1][2]
        # The two uncut end edges of a strip of squares are opposite.
        # The first end edge meets the surviving degree-five split corner.
        v = f[-1:] + f[:-1]
        m = len(v) // 2 - 1
        faces.extend([v[i], v[i + 1], v[-2 - i], v[-1 - i]] for i in range(m))
    names = {x: i for i, x in enumerate(sorted(set().union(*map(set, faces))))}
    return [[names[x] for x in f] for f in faces]


def connected(adj):
    q = [next(iter(adj))]
    reached = set(q)
    for x in q:
        for y in adj[x]:
            if y not in reached:
                reached.add(y)
                q.append(y)
    return reached == set(adj)


def shortest_odd(adj):
    """Shortest closed walk whose xor of edge bits is 1, or None."""
    best = None
    for start in adj:
        q = deque([(start, 0)])
        dist = {(start, 0): 0}
        while q:
            v, bit = q.popleft()
            nd = dist[v, bit] + 1
            if best is not None and nd >= best:
                break
            for w, b in adj[v]:
                state = w, bit ^ b
                if state == (start, 1):
                    best = nd
                    break
                if state not in dist:
                    dist[state] = nd
                    q.append(state)
    return best


def check(faces, k):
    # Glue edges with the same unordered endpoints. Two incidences at
    # every edge and circular links at every vertex give a closed surface.
    link = defaultdict(lambda: defaultdict(list))
    multiplicity = Counter()
    primal, support = defaultdict(set), defaultdict(set)
    for f in faces:
        assert len(f) == len(set(f)) == 4
        for i, x in enumerate(f):
            a, b = f[i - 1], f[(i + 1) % 4]
            link[x][a].append(b)
            link[x][b].append(a)
            multiplicity[tuple(sorted((x, b)))] += 1
            for j, y in enumerate(f):
                if x != y:
                    d = (i - j) % 2
                    support[x].add((y, d))
                    if d:
                        primal[x].add((y, d))
    assert set(multiplicity.values()) == {2}
    assert all(connected(L) and all(len(w) == 2 for w in L.values())
               for L in link.values())
    assert connected({x: set(L) for x, L in link.items()})
    n, m, f = len(link), len(multiplicity), len(faces)
    assert n - m + f == 1 and n == k * k - 1
    odd = shortest_odd(primal)
    width = shortest_odd(support)
    assert odd is not None and width == k
    degree = Counter(len(row) for row in link.values())
    print(f'V={n} E={m} F={f}  odd girth={odd}  transversal={width}  '
          f'degrees={dict(sorted(degree.items()))}')
    return degree


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('k', nargs='*', type=int, default=[7, 8, 9, 10, 14])
    parser.add_argument('--save', type=Path, help='folder for generated face lists')
    args = parser.parse_args()
    print('Independent face lists')
    for k in (7, 8):
        check(json.loads((HERE / f'{k * k - 1}.json').read_text()), k)
    print('Generated from the wiring diagram')
    for k in args.k:
        faces = build(k)
        counts = check(faces, k)
        more = int(k > 7)
        assert counts == {2: 2, 3: 12 + more, 4: k * k - 26 - 2 * more,
                          5: 10 + more, 6: 1}
        if args.save:
            args.save.mkdir(exist_ok=True, parents=True)
            (args.save / f'k{k}.json').write_text(json.dumps(faces) + '\n')
