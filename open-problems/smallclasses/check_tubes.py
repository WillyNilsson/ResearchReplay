"""Generate and check the bounded-degree counterexamples of Section 2.

Standard Python 3.10+, no third-party packages.  Use
    python3 check_tubes.py
or
    python3 check_tubes.py 9 24 --save example.json
Use --width for a separate search for a shortest essential walk, quadratic
in the order of the graph. Every list describing a face is in cyclic order.
"""

from collections import Counter, defaultdict, deque
from itertools import product
from pathlib import Path
import argparse
import json


def pairs(c):
    return zip(c, c[1:] + c[:1])


def cube(r):
    assert r >= 7 and r % 2 == 1
    names, squares = {}, set()

    def vertex(x):
        key = min(x, tuple(r - t for t in x))
        return names.setdefault(key, len(names))

    for i, t, u, v in product(range(3), (0, r), range(r), range(r)):
        f = []
        for a, b in ((u, v), (u + 1, v), (u + 1, v + 1), (u, v + 1)):
            x = [0, 0, 0]
            x[i], x[(i + 1) % 3], x[(i + 2) % 3] = t, a, b
            f.append(vertex(tuple(x)))
        variants = [f[j:] + f[:j] for j in range(4)]
        squares.add(min(tuple(z) for w in variants for z in (w, w[::-1])))
    assert len(names) == 3*r*r + 1 and len(squares) == 3*r*r
    support = [vertex((i, i, 0)) for i in range(r + 1)]
    support.extend(vertex((r - j % 2, r, j)) for j in range(1, r))
    assert len(names) == 3*r*r + 1 and len(set(support)) == 2*r
    corner = support[0]
    rim_links = defaultdict(set)
    base = []
    for f in sorted(squares):
        if corner not in f:
            base.append(list(f))
        else:
            for a, b in pairs(f):
                if corner not in (a, b):
                    rim_links[a].add(b)
                    rim_links[b].add(a)
    assert len(rim_links) == 6 and all(len(w) == 2 for w in rim_links.values())
    start = min(rim_links)
    rim = [start, min(rim_links[start])]
    while len(rim) < 6:
        nxt, = rim_links[rim[-1]] - {rim[-2]}
        assert nxt not in rim
        rim.append(nxt)
    assert start in rim_links[rim[-1]]
    col = {v: 2 for v in support[1:]}
    adj = defaultdict(set)
    for f in base:
        for a, b in pairs(f):
            adj[a].add(b)
            adj[b].add(a)
    for x in sorted(adj):
        if x not in col:
            col[x] = 0
            queue = [x]
            for z in queue:
                for y in adj[z]:
                    if y not in col:
                        col[y] = 1 - col[z]
                        queue.append(y)
    assert all(col[x] != col[y] for x in adj for y in adj[x])
    assert len(col) == 3*r*r and corner not in col
    assert rim and len({col[x] for x in rim}) == 3
    return base, rim, col


def certificate(base, rim):
    # The oriented chain identity for the Lean theorem. Edge coefficients
    # are expressed with the smaller endpoint first. Face signs are +1.
    z = Counter()
    for f, m in [(rim, 1)] + [(q, -1) for q in base]:
        for a, b in pairs(f):
            z[min(a, b), max(a, b)] += m if a < b else -m
    assert all(abs(w) in (0, 2) for w in z.values())
    chain = [(a, b) if w == 2 else (b, a) for (a, b), w in z.items() if w]
    assert len(chain) % 2 == 1
    assert Counter(a for a, b in chain) == Counter(b for a, b in chain)
    return chain


def make(r, n):
    assert n >= 1
    base, rim, col = cube(r)
    chain = certificate(base, rim)
    rings = [rim]
    faces = list(base)
    new = max(col) + 1
    layers = []
    for _ in range(n):
        low, high = rings[-1], list(range(new, new + 6))
        new += 6
        rings.append(high)
        for j in range(6):
            col[high[j]] = (col[low[j]] + 1) % 3
            faces.append([low[j - 1], low[j], high[j], high[j - 1]])
        layers.append(list(range(len(faces) - 5, len(faces))) + [len(faces) - 6])
    faces.append(rings[-1])
    tri, bits = [], {}
    for c, f in enumerate(faces, new):
        col[c] = 3
        for i, (x, y) in enumerate(pairs(f)):
            bits[min(x, y), max(x, y)] = 1
            bits[min(c, x), max(c, x)] = i % 2
            tri.append([x, y, c])
    centers = [[new + j for j in row] for row in layers]
    return dict(order=len(col), r=r, n=n, base=base, rim=rim,
                chain=chain, rings=rings, centers=centers,
                triangles=tri, colors=sorted(col.items()),
                edge_bits=[(x, y, b) for (x, y), b in sorted(bits.items())])


def connected(adj):
    q = [next(iter(adj))]
    reached = set(q)
    for v in q:
        for u in adj[v]:
            if u not in reached:
                q.append(u)
                reached.add(u)
    return reached == set(adj)


def verify(model, width=False):
    col = dict(model['colors'])
    p = {(x, y): b for x, y, b in model['edge_bits']}
    links = defaultdict(lambda: defaultdict(set))
    multiplicity = Counter()
    triangles = model['triangles']
    for f in triangles:
        assert len(set(f)) == len({col[x] for x in f}) == len(f) == 3
        assert sum(p[min(x, y), max(x, y)] for x, y in pairs(f)) % 2 == 0
        for j, v in enumerate(f):
            a, b = f[j - 1], f[(j + 1) % 3]
            multiplicity[min(v, b), max(v, b)] += 1
            links[v][a].add(b)
            links[v][b].add(a)
    assert multiplicity.keys() == p.keys() and set(multiplicity.values()) == {2}
    assert set(links) == set(col) and connected(links)
    for L in links.values():
        assert connected(L) and {len(x) for x in L.values()} == {2}
        assert len(L) % 2 == 0 and len(L) <= 10
    v, e, f = len(links), len(p), len(triangles)
    r, n = model['r'], model['n']
    assert v - e + f == 1 and v == model['order'] == 6*r*r + 12*n - 2
    assert model['chain'] == certificate(model['base'], model['rim'])
    assert sum(p[min(a, b), max(a, b)] for a, b in model['chain']) % 2 == 1
    for ring, row, next_ring in zip(model['rings'], model['centers'], model['rings'][1:]):
        assert set(Counter(col[x] for x in ring + row).values()) == {2, 6}
        for j, z in enumerate(row):
            a, b = ring[j], ring[(j + 1) % 6]
            c, d = next_ring[(j + 1) % 6], next_ring[j]
            assert set(links[z]) == {a, b, c, d}
    counts = sorted(Counter(col.values()).values())
    assert len(counts) == 4 and counts[0] >= 2*n
    print(f'r={r} N={n}  V={v} E={e} F={f}  degree ≤10, classes={counts}')
    if width:
        # A nonzero Z/2 cocycle on RP2 detects precisely the essential loops.
        adj = {v: [(x, p[min(v, x), max(v, x)]) for x in L] for v, L in links.items()}
        best = v + 1
        for x in adj:
            q = deque([(x, 0)])
            d = {(x, 0): 0}
            while q:
                a, b = q.popleft()
                step = d[a, b] + 1
                if step >= best:
                    break
                for c, t in adj[a]:
                    u = (c, b ^ t)
                    if u == (x, 1):
                        best = step
                        break
                    if u not in d:
                        d[u] = step
                        q.append(u)
        assert best == 2*r + 1
        print(f'  shortest essential length {best}')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled.')
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('parameters', nargs='*', type=int)
    ap.add_argument('--width', action='store_true')
    ap.add_argument('--save', type=Path)
    opt = ap.parse_args()
    if not opt.parameters and not opt.save:
        for r, n in [(7, 1), (9, 12), (11, 48)]:
            verify(make(r, n), True)
        verify(make(13, 4096), opt.width)
    elif len(opt.parameters) == 2:
        data = make(*opt.parameters)
        verify(data, opt.width)
        if opt.save:
            opt.save.write_text(json.dumps(data, separators=(',', ':')) + '\n')
    else:
        ap.error('Supply both r and N, or use the default test suite.')
