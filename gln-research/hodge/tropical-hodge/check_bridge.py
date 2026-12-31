#!/usr/bin/env python3
"""Finite checks for Tropical monodromy, cup product and integral cycles in families.

Uses only the Python standard library. Run without -O. Exterior degree is in
the order all f, then all e. A simplex is represented by a bit set.
Rank witnesses are computed modulo 1009. They are lower bounds in characteristic
zero, used in combination with D^2 = 0 and explicit surviving classes.
No test here establishes the general theorems.
"""

from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
from math import comb

if not __debug__:
    raise RuntimeError("Run without -O to enable the checks.")


def bits(mask):
    while mask:
        low = mask & -mask
        yield low
        mask ^= low


def pos(mask, i):
    return (mask & (i - 1)).bit_count()


def sign(n):
    return (-1) ** (n & 1)


def inversions(a, b):
    return sum(pos(b, i) for i in bits(a))


def clean(row):
    return {i: x for i, x in row.items() if x}


def B(J, s):
    # Coefficient in the ordered product, omitting a forbidden empty simplex.
    answer = {}
    e = J
    while True:
        f, r = J ^ e, s - e.bit_count()
        if f and r >= 0:
            answer[f, e, r] = sign(inversions(f, e))
        if not e:
            return answer
        e = (e - 1) & J


def add_terms(f, e, r, mask):
    for i in bits(mask & ~f):
        yield (f | i, e, r), sign(pos(f, i))
    if r:
        for i in bits(mask & ~e):
            yield (f, e | i, r - 1), sign(f.bit_count() + pos(e, i))


def differential(x, mask):
    out = defaultdict(int)
    for (f, e, r), value in x.items():
        for key, coefficient in add_terms(f, e, r, mask):
            out[key] += value * coefficient
    return clean(out)


def contraction(x, i):
    out = {}
    for (f, e, r), value in x.items():
        if e & i:
            out[f, e ^ i, r] = value * sign(f.bit_count() + pos(e, i))
    return out


def column_rank(columns, p=1009):
    pivots = {}
    for v in columns:
        v = {i: x % p for i, x in v.items() if x % p}
        while v:
            first = min(v)
            a = v[first]
            if first not in pivots:
                inv = pow(a, -1, p)
                pivots[first] = {i: x * inv % p for i, x in v.items()}
                break
            for i, x in pivots[first].items():
                t = (v.get(i, 0) - a * x) % p
                if t:
                    v[i] = t
                else:
                    v.pop(i, None)
    return len(pivots)


def fixed_union(m, s):
    J = (1 << m) - 1
    cells = defaultdict(list)
    # Each index is in f, e, or both. This enumerates the WHOLE complex.
    for pattern in product((1, 2, 3), repeat=m):
        f = sum(1 << i for i, t in enumerate(pattern) if t & 1)
        e = sum(1 << i for i, t in enumerate(pattern) if t & 2)
        r = s - e.bit_count()
        if f and r >= 0:
            cells[f.bit_count() - 1 - r].append((f, e, r))
    ranks = defaultdict(int)
    for q, states in cells.items():
        cols = []
        for state in states:
            v = dict(add_terms(*state, J))
            assert not differential(v, J)
            assert (J, 0, s) not in v
            cols.append(v)
        ranks[q] = column_rank(cols)
    for q, states in cells.items():
        expected = int(s < m and q == m - 1 - s)
        assert len(states) - ranks[q] - ranks[q - 1] == expected
    cycle = B(J, s)
    assert cycle[J, 0, s] == 1
    if s < m:
        assert not differential(cycle, J)
    else:
        expected = {(i, J, s - m): -1 for i in bits(J)}
        assert differential(cycle, J) == expected
    return sum(map(len, cells.values()))


def cochain_map(m):
    # Put an extra vertex in each possible order position.
    K = (1 << (m + 1)) - 1
    cases = 0
    for extra in bits(K):
        J = K ^ extra
        for s in range(m):
            x = B(J, s)
            nx = {(f, e, r-1): a for (f, e, r), a in x.items() if r}
            assert nx == B(J, s-1)
            assert differential(x, K) == {
                k: sign(pos(K, extra)) * a for k, a in B(K, s).items()
            }
            for i in bits(J):
                assert contraction(x, i) == {
                    k: sign(pos(J, i)) * a for k, a in B(J ^ i, s-1).items()
                }
                cases += 1
    return cases


def trace(m, S, e, finite):
    if (e & ~S) or e.bit_count() != m - 1:
        return 0
    missing = S ^ e
    if not (missing & finite):
        return 0
    return sign(comb(m, 2) + pos(S, missing))


def trace_boundaries(m):
    T = (1 << (m+1)) - 1
    cases = 0
    for nfinite in range(1, m+2):
        finite = (1 << nfinite) - 1
        for j in bits(T):
            S = T ^ j
            if not (S & finite):
                continue
            # The extra index j can be either a vertex or a ray.
            assert sign(pos(T, j)) * trace(m+1, T, S, finite) == (
                sign(comb(m+1, 2)) * bool(j & finite))
            for i in bits(S):
                I = T ^ i
                add = sign(pos(T, j)) * trace(m+1, T, I, finite)
                remove = sign(m + pos(I, j)) * trace(m, S, I ^ j, finite)
                assert add + remove == 0
                internal = sign(m + pos(S, i)) * trace(m, S, S ^ i, finite)
                assert internal == sign(comb(m+1, 2)) * bool(i & finite)
                if not i & finite:  # Freed infinite endpoint
                    assert trace(m, S, S ^ i, finite) == 0
                for l in bits(S ^ i):
                    pair = S ^ i ^ l
                    assert sum(sign(pos(pair, z)) * trace(m, S, pair | z, finite)
                               for z in bits((i | l) & finite)) == 0
                cases += 1
    return cases


def cup(m):
    # Direct Alexander-Whitney product of the degree-zero-in-u terms.
    J = (1 << m) - 1
    for s in range(m):
        t = m - 1 - s
        values = []
        for (f, e, r), x in B(J, s).items():
            if r:
                continue
            for (g, h, k), y in B(J, t).items():
                if k or (e & h) or (f | g) != J:
                    continue
                if f.bit_length() != (g & -g).bit_length():
                    continue
                exponent = e.bit_count() * (g.bit_count() - 1) + inversions(e, h)
                values.append(x * y * sign(exponent) * trace(m, J, e | h, J))
        a = s - t
        assert values == [sign(a*(a-1)//2)]
    return m


def det(x, y):
    return x[0]*y[1] - x[1]*y[0]


def curve(length):
    # A balanced triangle with one unbounded end per vertex.
    # Bounded edges oriented around the circuit. Each vertex is unimodular.
    ends = [(-1, -1), (2, -1), (-1, 2)]
    directions = [(1, 0), (-1, 1), (0, -1)]
    points = [(0, 0), (length, 0), (0, length)]
    wave_values = []
    for i, d in enumerate(directions):
        w = ends[i]
        assert all(w[r] + d[r] == directions[i-1][r] for r in range(2))
        assert abs(det(d, w)) == 1
        tangent_displacement = tuple(points[(i+1) % 3][r] - points[i][r] for r in range(2))
        # Evaluation of the ordinary form vanishing on the end and
        # normalized to be 1 on the outgoing bounded ray.
        wave_values.append(Q(det(tangent_displacement, w), det(d, w)))
    assert wave_values == [length]*3
    # Cellular H^01 = edge cocycles modulo differences, compact ends cancel.
    boundary = [{i: -1, (i+1) % 3: 1} for i in range(3)]
    assert column_rank(boundary) == 2
    # The Gysin matrix is the incidence matrix times reciprocal edge lengths.
    assert all(sum(col.get(i, 0)*a/length for col, a in zip(boundary, wave_values)) == 0
               for i in range(3))
    assert sum(wave_values) == 3*length > 0
    # Any finite vertex heights disappear from the degree formula.
    h = [Q(19, 7), Q(-3, 5), Q(4, 9)]
    degrees = [1+(h[i-1]+h[(i+1) % 3]-2*h[i])/length for i in range(3)]
    assert sum(degrees) == 3


def surface(lam, mu):
    # Blow up the first cone of the fan of P^2, allowing nonprimitive rays.
    rays = [(Q(1), Q(0)), (lam, mu), (Q(0), Q(1)), (Q(-1), Q(-1))]
    H = [[Q(0) for _ in rays] for _ in rays]
    for i, x in enumerate(rays):
        before, after = rays[i-1], rays[(i+1) % 4]
        H[i-1][i] = H[i][i-1] = 1 / det(before, x)
        H[i][i] = -det(before, after) / (det(before, x)*det(x, after))
    for i in range(4):
        for j in range(2):
            assert sum(H[i][k] * rays[k][j] for k in range(4)) == 0
    def pair(x, y):
        return sum(x[i]*H[i][j]*y[j] for i in range(4) for j in range(4))
    pull = [[1, lam, 0, 0], [0, mu, 1, 0], [0, 0, 0, 1]]
    E = [0, 1, 0, 0]
    assert all(pair(x, y) == 1 for x in pull for y in pull)
    assert all(pair(x, E) == 0 for x in pull)
    assert pair(E, E) == -1 / (lam * mu)


def wave_ranks(Bs, p):
    # Common kernel on the middle bidegree of an exterior algebra.
    n = len(Bs[0])
    full = (1 << n) - 1
    cols = []
    for x in range(full+1):
        if x.bit_count() != p:
            continue
        for y in range(full+1):
            if y.bit_count() != p:
                continue
            image = defaultdict(int)
            for i in bits(x):
                for j in bits(full ^ y):
                    for k, B_matrix in enumerate(Bs):
                        value = B_matrix[i.bit_length()-1][j.bit_length()-1]
                        image[k, x ^ i, y | j] += value * sign(pos(x, i)+p-1+pos(y, j))
            cols.append(image)
    return len(cols) - column_rank(cols)


def tori():
    for g in range(1, 6):
        identity = [[int(i == j) for j in range(g)] for i in range(g)]
        for p in range(g+1):
            dim = comb(g, p)**2
            if p:
                dim -= comb(g, p+1)*comb(g, p-1)
            assert wave_ranks([identity], p) == dim
            # A rationally independent list of all symmetric entries.
            # The fixed class includes the p-th power of the polarization.
            symmetric = [[[int((min(i, j), max(i, j)) == (r, s))
                           for i in range(g)] for j in range(g)]
                         for r in range(g) for s in range(r, g)]
            assert wave_ranks(symmetric, p) == 1


def wall(m):
    from math import gcd
    h = (1, m, m)
    transversals = [(0, 0, -1), (0, -1, 0), (0, 1, 1)]
    assert all(sum(x[i] for x in transversals) == 0 for i in range(3))
    indices = []
    for q in transversals:
        minors = [h[i]*q[j] - h[j]*q[i] for i, j in ((0,1), (0,2), (1,2))]
        assert gcd(*minors) == 1
        indices.append(abs(minors[-1]))
    assert indices == [m, m, 0]


def main():
    states = sum(fixed_union(m, s) for m in range(1, 8) for s in range(m+2))
    print("Fixed-union basis states checked with multiplicity:", states)
    print("Cochain contraction tests:", sum(cochain_map(m) for m in range(1, 10)))
    print("Trace incidence tests:", sum(trace_boundaries(m) for m in range(1, 16)))
    print("Paired Alexander-Whitney positions:", sum(cup(m) for m in range(1, 11)))
    positives = [Q(1), Q(2, 3), Q(11, 7), Q(19, 23), Q(11)]
    for length in positives:
        curve(length)
    for lam, mu in product(positives, repeat=2):
        surface(lam, mu)
    for m in range(1, 501):
        wall(m)
    tori()
    print("Passed 5 metric triangles, 25 surface subdivisions, 500 wall index tests and torus tests through dimension 5.")


if __name__ == "__main__":
    main()
