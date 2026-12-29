#!/usr/bin/env python3
"""Independent exact checks for BookCone.tex. Requires only the Python standard library."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import gcd

LABELS = tuple(range(5))
PAIRS = tuple(combinations(LABELS, 2))
CUTS = tuple((i,) for i in LABELS) + PAIRS


def cut(subset):
    return tuple(int((i in subset) != (j in subset)) for i, j in PAIRS)


def metric(pair):
    return tuple(2 - x for x in cut(pair))


def delta(pair):
    return tuple(1 - 2*x for x in cut(pair))


def dot(v, w):
    return sum(a*b for a, b in zip(v, w))


def primitive(v):
    divisor = gcd(*v)
    return tuple(a//divisor for a in v) if divisor > 1 else tuple(v)


def normal(rows):
    """Integer row reduction. Return a primitive null vector or None at rank below 9."""
    rows = list(rows)
    pivots = []
    for j in range(10):
        p = len(pivots)
        first = next((k for k in range(p, 9) if rows[k][j]), None)
        if first is None:
            continue
        rows[p], rows[first] = rows[first], rows[p]
        pivot = rows[p][j]
        for k in range(p+1, 9):
            b = rows[k][j]
            if b:
                rows[k] = primitive([pivot*x - b*y for x, y in zip(rows[k], rows[p])])
        pivots.append(j)
    if len(pivots) != 9:
        return None
    v = [0]*10
    v[next(j for j in range(10) if j not in pivots)] = 1
    for j, r in reversed(list(zip(pivots, rows))):
        rhs = -dot(r, v)
        v = [a*r[j] for a in v]
        v[j] = rhs
        v = list(primitive(v))
    assert any(v) and gcd(*v) == 1
    return tuple(v)


def cut_facets():
    """Every facet of the full-dimensional cut cone contains nine independent rays."""
    rays = tuple(map(cut, CUTS))
    count = Counter()
    found = set()
    for rows in combinations(rays, 9):
        count["all"] += 1
        v = normal(rows)
        if v is None:
            continue
        assert all(dot(v, r) == 0 for r in rows)
        count["independent"] += 1
        signs = [dot(v, r) for r in rays]
        assert any(signs)
        if max(signs) <= 0:
            found.add(tuple(-x for x in v))
        elif min(signs) >= 0:
            found.add(v)
    triangles = set()
    for triple in combinations(LABELS, 3):
        edges = tuple(combinations(triple, 2))
        for longest in edges:
            triangles.add(tuple(int(e in edges)-2*int(e == longest) for e in PAIRS))
    pentagons = {tuple(-x for x in delta(e)) for e in PAIRS}
    assert len(triangles) == 30 and len(pentagons) == 10
    assert count["all"] == 5005 and count["independent"] > 0
    assert found == triangles | pentagons
    print(f"Cut facets: {count['all']} subsets, {count['independent']} independent, "
          f"{len(triangles)} triangles and {len(pentagons)} pentagons.")


def linear_identities():
    """Test linear identities on every coordinate vector, for every labeling."""
    decompositions = 0
    for pair in PAIRS:
        a, b = pair
        tips = [i for i in LABELS if i not in pair]
        for e in PAIRS:
            measured = dot(delta(pair), metric(e))
            assert measured == (2 if e == pair else -4 if set(pair) & set(e) else -2)
            d = tuple(int(r == e) for r in PAIRS)

            def entry(i, j):
                return d[PAIRS.index(tuple(sorted((i, j))))]

            terms = [(dot(delta(pair), d), metric(pair))]
            for i in tips:
                j, k = [p for p in tips if i != p]
                terms.append((entry(a, i)+entry(b, i)-entry(a, b), cut((i,))))
                for s in pair:
                    terms.append((entry(s, j)+entry(s, k)-entry(j, k), cut((s, i))))
            assert tuple(sum(c*r[j] for c, r in terms) for j in range(10)) == tuple(2*x for x in d)
            decompositions += 1
    print(f"Linear reduction: {decompositions} basis decompositions and as many pentagon evaluations.")

def plus(u, v):
    return tuple(a+b for a, b in zip(u, v))


def minus(u, v):
    return tuple(a-b for a, b in zip(u, v))


def scale(a, v):
    return tuple(a*x for x in v)


def perp(v):
    return (-v[1], v[0])


def norm2(v):
    return dot(v, v)


def project(v, u):
    """Orthogonal projection of u onto the perpendicular to v."""
    return scale(Q(dot(perp(v), u), norm2(v)), perp(v))


def edge_variations():
    """Exact stationary examples include tangent routes and both signs of height."""
    a, b = (-1, 0), (1, 0)
    ex, ey = (1, 0), (0, 1)
    count = Counter()
    grid = tuple(product(range(-5, 6), range(1, 5)))
    for (x, h), (z, k) in product(grid, repeat=2):
        t = Q(k*x+h*z, h+k)
        if abs(t) > 1:
            continue
        count["all"] += 1
        count["interior" if abs(t) < 1 else "endpoint"] += 1
        trace = 0
        for p, q in (((x, h), (z, -k)), ((z, -k), (x, h))):
            y, v = p[1], q[1]
            r = minus(p, q)
            ra, rb = minus(p, a), minus(p, b)
            # Normalize each edge with mu = distance. Then A/a and B/b below
            # are rational and their two anchor forces sum to the edge force.
            alpha = Q(y-v, y) * (1-t)/2
            beta = Q(y-v, y) * (1+t)/2
            assert plus(scale(alpha, ra), scale(beta, rb)) == r
            assert (alpha+beta)*y == y-v
            for u in (ex, ey):
                step = scale(y, u)
                term = minus(project(r, scale(y-v, u)),
                             plus(scale(alpha, project(ra, step)), scale(beta, project(rb, step))))
                trace += dot(step, term)
            obstruction = dot(ra, project(r, rb))
            assert obstruction == (t+1)*(t-1)*norm2(project(r, ex))
            assert (obstruction < 0) == (abs(t) < 1)
            assert dot(ra, project(ra, rb)) == dot(ra, project(rb, rb)) == 0
        assert trace == 0
    assert min(count["endpoint"], count["interior"]) > 0
    print(f"Variation identities: {count['all']} rational chords, "
          f"{count['interior']} interior and {count['endpoint']} tangent, both orientations.")



def components(edges):
    """Return pairs (is_bipartite, cycle_rank) over non-isolated components."""
    adj = {}
    for i, j in edges:
        adj.setdefault(i, []).append(j)
        adj.setdefault(j, []).append(i)
    color = {}
    for u in adj:
        if u in color:
            continue
        stack = [u]
        color[u] = 0
        ok = True
        vertices = twice_edges = 0
        while stack:
            v = stack.pop()
            vertices += 1
            twice_edges += len(adj[v])
            for w in adj[v]:
                if w not in color:
                    color[w] = 1 - color[v]
                    stack.append(w)
                elif color[w] == color[v]:
                    ok = False
        yield ok, twice_edges//2 - vertices + 1


def graph_reduction():
    """Exhaust five-tip graphs, with isolated vertices allowed."""
    all_graphs = [frozenset(c) for size in range(11) for c in combinations(PAIRS, size)]
    admissible = [g for g in all_graphs if all(b or rank <= 1 for b, rank in components(g))]
    retained = [f for f in all_graphs if f and not any(b for b, _ in components(f))]
    checked = 0
    for g in admissible:
        for f in retained:
            if f <= g:
                vertices = {i for e in f for i in e}
                assert f == {e for e in g if set(e) <= vertices}
                checked += 1
    assert checked > 0
    print(f"Graph reduction: {len(admissible)} admissible five-tip graphs, "
          f"{checked} nonempty retained subgraphs across these graphs.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use Python without -O so assertions are active.")
    cut_facets()
    linear_identities()
    edge_variations()
    graph_reduction()

