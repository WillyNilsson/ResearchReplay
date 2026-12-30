"""Finite character checks for the Beauville surface, with assertions enabled.

All twisting differences use the pullback convention of Galkin--Shinder.
Python 3.10+ and the standard library only. Nothing here proves the geometric
identification of the torsion group or survival in a mutation filtration.
"""
from functools import cache
from itertools import product, combinations
from math import perm, prod
from collections import Counter

# t is the multiplier, x,y the two ordinary characters
TORSION = tuple(product(range(5), repeat=3))
INDEX = {t: i for i, t in enumerate(TORSION)}
ZERO = (0, 0, 0)
ALL = (1 << len(TORSION))-1
CURVES = (((1, 0), (0, 1), (3, 3)), ((2, 1), (4, 3), (3, 2)))


def sub(x, y):
    return tuple((a-b) % 5 for a, b in zip(x, y))


@cache
def sections(i, a):
    """Character multiplicities on a plane quintic. Z has exponent < 5."""
    X, Y, K = CURVES[i]
    out = {}
    for z in range(min(5, a+1)):
        for x in range(a-z+1):
            y = a-x-z
            w = tuple((x*X[j]+y*Y[j]+a*K[j]) % 5 for j in (0, 1))
            out[w] = out.get(w, 0)+1
    return out


@cache
def groups(i, a):
    return (sections(i, a), {sub((0, 0), w): n
                             for w, n in sections(i, 2-a).items()})


@cache
def h(a, b, chi=ZERO):
    t, x, y = chi
    dims = [0, 0, 0]
    if t:
        # Nonzero multiplier case of the paper.
        dims[int(a < 1)+int(b < 1)] = abs((a-1)*(b-1))
        return tuple(dims)
    for i, c in enumerate(groups(0, a)):
        for j, d in enumerate(groups(1, b)):
            for w, n in c.items():
                target = sub(sub((0, 0), (x, y)), w)
                dims[i+j] += n*d.get(target, 0)
    return tuple(dims)


def types(c):
    return (((0, 0), (-1, 0), (c-1, -1), (c-2, -1)),
            ((0, 0), (0, -1), (-1, c-1), (-1, c-2)),
            ((0, 0), (-1, c), (-1, c-1), (-2, -1)),
            ((0, 0), (c, -1), (c-1, -1), (-1, -2)))


def diff(x, y):
    return x[0]-y[0], x[1]-y[1]


def links(seq, twists):
    """Forward arrows and the wrap around to the anticanonical translate."""
    ext_seq = seq+((-2, -2),)
    ext_tw = twists+(twists[0],)
    return [h(*diff(ext_seq[i+1], ext_seq[i]), sub(ext_tw[i+1], ext_tw[i]))
            for i in range(4)]


def exceptional(seq, twists):
    return all(not any(h(*diff(seq[i], seq[j]), sub(twists[i], twists[j])))
               for i, j in combinations(range(4), 2))


@cache
def successors(a, b):
    # For every earlier torsion label, the bitset of allowed later labels.
    steps = [t for t in TORSION if not any(h(a, b, t))]
    return tuple(sum(1 << INDEX[sub(t, d)] for d in steps) for t in TORSION)


def indices(mask):
    while mask:
        yield (mask & -mask).bit_length()-1
        mask &= mask-1


def count(seq, allowed=ALL):
    edges = {(i, j): successors(*diff(seq[i], seq[j]))
             for i, j in combinations(range(4), 2)}
    total = 0
    for a in indices(edges[0, 1][0] & allowed):
        last = edges[0, 3][0] & edges[1, 3][a] & allowed
        for b in indices(edges[0, 2][0] & edges[1, 2][a] & allowed):
            total += (last & edges[2, 3][b]).bit_count()
    return total


def partitions(labels=(0,)):
    """Each unordered partition once, numbered by first appearances."""
    if len(labels) == 4:
        yield labels
        return
    for new in range(max(labels)+2):
        yield from partitions(labels+(new,))


def spectrum(seq, c):
    totals = Counter()
    ordinary = []
    steps = {(i, j): successors(*diff(seq[i], seq[j]))
             for i, j in combinations(range(4), 2)}

    def allowed(blocks, indices_so_far=()):
        j = len(indices_so_far)
        if j == 4:
            yield tuple(TORSION[i] for i in indices_so_far)
            return
        shift = 25*blocks[j]
        mask = 1 << shift
        if blocks[j] in blocks[:j]:
            mask = ((1 << 25)-1) << shift
            for i, t in enumerate(indices_so_far):
                if blocks[i] == blocks[j]:
                    mask &= steps[i, j][t]
        for x in indices(mask):
            yield from allowed(blocks, indices_so_far+(x,))

    for blocks in partitions():
        k = len(set(blocks))
        multiplicity = perm(4, k-1)*25**(k-1)
        for t in allowed(blocks):
            assert exceptional(seq, t)
            if k == 1:
                assert t == (ZERO,)*4
                ordinary.append(seq)
            a, b, d, wrap = links(seq, t)
            u = h(*diff(seq[2], seq[0]), sub(t[2], t[0]))
            v = h(*diff(seq[3], seq[1]), sub(t[3], t[1]))
            assert all(x[0] == 0 for x in (a, b, d, wrap, u, v))
            assert a[2] in (2, 3) and d[2] in (2, 3) and wrap[2] > 0
            assert (b[2] == 0) == (c >= 1 and blocks[1] != blocks[2])
            if b[2]:
                r, D = 4, wrap[2]*a[2]*b[2]*d[2]
            else:
                assert a[1]*b[1]*u[2] == b[1]*d[1]*v[2] == 0
                r = 3
                D = wrap[2]*(a[2]*b[1]*d[2]+a[2]*v[2]+u[2]*d[2])
            assert D > 1
            if (r+2, D) in ((6, 81), (6, 108)):
                assert k == 1
            # Verify maximal contributions for every subset within one copy.
            weights = Counter()
            for length in range(1, 5):
                for path in combinations(range(4), length):
                    arrows = [h(*diff(seq[j], seq[i]), sub(t[j], t[i]))
                              for i, j in zip(path, path[1:])]
                    for degrees in product((1, 2), repeat=len(arrows)):
                        n = prod(g[p] for g, p in zip(arrows, degrees))
                        if n:
                            score = 1+sum(p-1 for p in degrees)
                            assert score <= r
                            if score == r:
                                assert path[0] == 0 and path[-1] == 3
                            weights[score] += n
            assert wrap[2]*weights[r] == D
            totals[r+2, D] += multiplicity
    return totals, ordinary


M = [(659201, 659201), (608801, 625000), (530200, 543200),
     (492400, 474200), (484900, 444100), (484900, 436600)]


def path_check(c, m=3):
    """Compare the matrix walk coefficients with all evaluation subsets."""
    seq = types(c)[0]
    labels = tuple((j, 0, 0) for j in range(4))
    slots = [(q, i) for q in range(m) for i in reversed(range(4))]

    @cache
    def arrow(k, l):
        a, j = slots[k]
        b, i = slots[l]
        gap = b-a
        u, v = (s-2*gap for s in diff(seq[j], seq[i]))
        p = int(u < 1)+int(v < 1)
        n = abs((1-u)*(1-v))
        dims = h(u, v, sub(labels[j], labels[i]))
        assert p in (1, 2) and sum(dims) == dims[p] == n
        return p-1, n

    # For any insertion replacing one nonzero edge by two nonzero edges,
    # check directly that its total weight does not decrease.
    for i, j, k in combinations(range(len(slots)), 3):
        a, b, d = (arrow(i, j), arrow(j, k), arrow(i, k))
        if a[1]*b[1]*d[1]:
            assert a[0]+b[0] >= d[0]
    # Walk recurrence evaluated as a Laurent polynomial in x.
    walks = []
    for l in range(len(slots)):
        values = Counter({-1: 1})
        for k in range(l):
            inc, d = arrow(k, l)
            for w, mult in walks[k].items():
                values[w+inc] += mult*d
        walks.append(+values)
    # Independent exhaustive enumeration using the last vertex.
    last = len(slots)-1
    total = Counter()
    for mask in range(1 << last):
        route = [*indices(mask), last]
        w, dim = -1, 1
        for k, l in zip(route, route[1:]):
            inc, d = arrow(k, l)
            w, dim = w+inc, dim*d
        if dim:
            assert w >= 0 or len(route) <= 2
            total[w] += dim
    assert total == walks[-1]
    if c >= 2:
        assert max(total) == 3*m-2
        assert total[max(total)]*2*(c+1) == (16*(c*c-1))**m


def checks():
    for c in range(13):
        path_check(c)
    print("Transfer polynomials agree for 13 choices of c and three copies.")
    assert h(0, 0) == (1, 0, 0)
    for i in range(2):
        for a in range(-10, 11):
            g0, g1 = groups(i, a)
            assert sum(g0.values())-sum(g1.values()) == 5*(a-1)
            assert all(x > 0 for x in g0.values())
    for i, dims in ((1, [3, 3, 3, 4]), (0, [3, 3, 3, 3])):
        s = types(i)[0]
        u = (ZERO,)*4
        assert exceptional(s, u)
        assert [row[2] for row in links(s, u)] == dims
        print(f"I_{i}: {dims}, product {prod(dims)}")
    labels = tuple((j, 0, 0) for j in range(4))
    for c in range(-50, 51):
        for s in types(c):
            assert exceptional(s, labels)
        if c >= 2:
            arr = links(types(c)[0], labels)
            assert arr == [(0, 0, 2), (0, 2*(c-1), 0),
                           (0, 0, 2), (0, 0, 2*(c+1))]
            assert prod(map(sum, arr)) == 16*(c*c-1)
    print(" c         I        II       III        IV")
    trivial = []
    for c in range(-10, 13):
        data = [count(s) for s in types(c)]
        i, j = M[min(5, abs(c))]
        assert data == [i, j, j, i]
        print(f"{c:2d}", *(f"{n:9d}" for n in data))
        for s in types(c):
            n = count(s, (1 << 25)-1)
            if n:
                trivial.append((s, n))
    assert sum(dict(trivial).values()) == 6
    print("Zero-multiplier normalized lists:", sum(dict(trivial).values()))
    zero_sector = []
    for c in range(7):
        for i, seq in enumerate(types(c)[:2]):
            pairs, single = spectrum(seq, c)
            assert sum(pairs.values()) == count(seq)
            zero_sector.extend(single)
            print(("I", "II")[i], c, sorted(pairs.items()))
            if c >= 4:
                assert set(pairs) == {(5, d*(c*c-1)) for d in (16, 24, 36)}
    assert zero_sector == [*types(0)[:2], types(1)[0]]


if __name__ == "__main__":
    checks()
