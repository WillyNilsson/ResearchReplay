"""Exact signed monomials for the six-switch calculation in cube.tex.

No dependencies. The local elliptic curve Massey identity and the
deformation theory are written arguments, not checked by this program.
"""
from itertools import combinations, permutations, product
from collections import Counter

edges = list(combinations(range(4), 2))
idx = {pair: j for j, e in enumerate(edges) for pair in (e, e[::-1])}
inc = [[e for e in range(6) if i in edges[e]] for i in range(4)]
masks = (0, 0x2222022002200000, 0x0a0e06040e0c0400,
         0x00580062008c00d0, 0x00005b4a0000b004, 0x000000004d242882)


def bit(g, e):
    return (g >> e) & 1


def bits(g):
    return tuple(sum(bit(g, e) for e in a) % 2 for a in inc)


def label(g):
    return tuple((bit(g, a) ^ bit(g, c)) + 2 * (bit(g, b) ^ bit(g, c)) for a, b, c in inc)


def epsilon(x, y):
    return int(bool(x and y and x != y))


# Four signed permutation factors act on basis positions
# by |x> -> (-1)^(z.x + s) |x xor h>.
def step(g, e):
    s = bit(masks[e], g & ~(1 << e))
    h = z = 0
    for i in edges[e]:
        a, b, c = inc[i]
        if e == a and bit(g, b) == bit(g, c):
            h ^= 1 << i
        if e == b and bit(g, a) == bit(g, c):
            z ^= 1 << i
        if e == c and bit(g, a) == bit(g, b) == 1:
            s ^= 1
    return h, z, s


def path(g, p):
    h = z = s = 0
    for e in p:
        H, Z, S = step(g, e)
        s ^= S ^ (h & Z).bit_count() % 2
        h ^= H
        z ^= Z
        g ^= 1 << e
    return h, z, s


def compare(g, p, sign):
    v, w = path(g, p), path(g, p[::-1])
    assert v[:2] == w[:2] and (v[-1] ^ w[-1]) == sign % 2


def degree(g, h):
    # First Ext degree, or None when some unchanged place has different labels.
    v, u, a, b = bits(g), bits(h), label(g), label(h)
    if any(v[i] == u[i] and a[i] != b[i] for i in range(4)):
        return None
    d = sum(x for x, y in zip(v, u) if x != y) + (sum(u)-sum(v))//2
    assert 2*d == sum(x != y for x, y in zip(v, u))
    return d



def check():
    assert len({(bits(g), label(g)) for g in range(64)}) == 64
    paths = Counter()
    for g in range(64):
        v, a = bits(g), label(g)
        assert Counter(degree(g, h) for h in range(64)) == {0:1, 1:6, 2:8, None:49}
        for e, (i,j) in enumerate(edges):
            n = g ^ (1 << e)
            b = label(n)
            assert degree(g, n) == 1 and path(g, [e,e]) == (0,0,0)
            assert sum(v[r]+epsilon(a[r],b[r]) for r in (i,j)) % 2 == 0
            # Return sign, with mu coordinates B for equal bits, +C(10), -C(01).
            scalar = -1 if v[i] == v[j] else 1
            sign = (-1)**((1-v[j])*v[i])
            mu = 1 if v[i] == v[j] else (1 if v[i] else -1)
            assert sign*scalar + mu == 0
            paths["returns and inversion"] += 1
        for e, f in combinations(range(6),2):
            h = g ^ (1 << e) ^ (1 << f)
            i,j = edges[e]
            k,l = edges[f]
            if {i,j}.isdisjoint((k,l)):
                assert degree(g,h) == 2
                compare(g, [e,f], 1+(v[i]+v[j])*(v[k]+v[l]))
                paths["commuting squares with graded signs"] += 1
            else:
                assert degree(g,h) is None
                paths["orthogonal two-switch endpoints"] += 1
        for i in range(4):
            for j,k,l in permutations(t for t in range(4) if t!=i):
                if j>l:
                    continue
                moves = [idx[i,u] for u in (j,k,l)]
                h = g
                for e in moves:
                    h ^= 1 << e
                assert label(g)[i] == label(h)[i] and degree(g,h) == 2
                x,y,z = v[j],v[k],v[l]
                compare(g, moves, 1+v[i]+x+z+x*y+x*z+y*z)
                paths["opposite star orders"] += 1
        for p in product(range(6), repeat=3):
            h = g
            for e in p:
                h ^= 1 << e
            d = degree(g,h)
            if d == 2:
                assert len(set.intersection(*(set(edges[e]) for e in p))) == 1
                assert len(set(p)) == 3
            elif d == 1:
                assert len(set(p)) < 3
            else:
                assert d is None
            paths["ordered triples classified"] += 1
    for key in sorted(paths):
        print(paths[key], key)


if __name__ == "__main__":
    check()

