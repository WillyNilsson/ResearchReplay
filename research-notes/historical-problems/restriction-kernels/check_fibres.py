"""Exhaust the finite module calculations in fibres.tex. Python 3, no dependencies."""
from collections import Counter
from itertools import permutations, product, combinations

M = tuple(range(4))  # two bits, with basis 1, 2
S = tuple(permutations(M))
one = M

def mul(g, h):
    return tuple(g[h[x]] for x in M)

def lin(g):
    return tuple(x ^ g[0] for x in g)

def alt(x, y):
    return ((x & 1) & (y >> 1)) ^ ((x >> 1) & (y & 1))

def groups():
    found = {frozenset([one])}
    todo = list(found)
    while todo:
        G = todo.pop()
        for g in S:
            if g in G:
                continue
            H = set(G)
            H.add(g)
            while True:
                J = H | {mul(x, y) for x, y in product(H, repeat=2)}
                if J == H:
                    break
                H = J
            K = frozenset(H)
            if K not in found:
                found.add(K)
                todo.append(K)
    assert len(found) == 30
    return sorted(map(sorted, found))

def cocycles(G):
    # Extend along a generating set. Do not assume the restriction formula.
    def extend(c):
        if len(c) == len(G):
            yield tuple(c[g] for g in G)
            return
        g = next(g for g in G if g not in c)
        for u in M:
            d = dict(c)
            d[g] = u
            consistent = True
            while consistent:
                start = len(d)
                for x, y in product(tuple(d), repeat=2):
                    z = mul(x, y)
                    v = d[x] ^ lin(x)[d[y]]
                    if z in d and d[z] != v:
                        consistent = False
                        break
                    d[z] = v
                if len(d) == start:
                    break
            if consistent:
                yield from extend(d)
    return set(extend({one: 0}))

def xor(x, y):
    return tuple(a ^ b for a, b in zip(x, y))

def binary_span(vectors):
    V = {0}
    for v in vectors:
        V |= {v ^ w for w in V}
    return V

def residual_check():
    counts = Counter()
    seen = 0
    for G in groups():
        H = set(map(lin, G))
        K = [g[0] for g in G if lin(g) == one]
        end = [h for i, j in product(M, repeat=2)
               for h in [(0, i, j, i ^ j)]
               if all(mul(h, x) == mul(x, h) for x in H)]
        cob = {tuple(lin(g)[x] ^ x for g in G) for x in M}
        Z = cocycles(G)
        seen += len(Z)
        inflate = {tuple(h[g[0]] for g in G) for h in end}
        assert Z == {xor(c, z) for c in cob for z in inflate}
        inv = {tuple(z[j] for j, g in enumerate(G) if lin(g) == one) for z in Z}
        assert len(inv) * len(cob) == len(Z)
        for h in end:
            assert all(not alt(t, h[t]) for t in K) == (
                all(h[t] == t for t in K) or all(h[t] == 0 for t in K))
        rows = [sum(alt(t, h[t]) << j for j, h in enumerate(end)) for t in K]
        r = len(binary_span(rows))
        assert r * (1 if len(K) == 1 else 2) == len(inv)
        assert r <= 8
        if len(H) == 6:
            assert r == 1
        counts[r.bit_length() - 1] += 1
    assert max(counts) == 3
    print("Affine subgroups =", sum(counts.values()), "normalized cocycles =", seen)
    print("Full inflated space: number by independent row conditions =", sorted(counts.items()))

def cm_check():
    def q(v):
        return alt(v & 3, v >> 2)
    U = set(M)
    planes = {tuple(sorted([0, x, y, x ^ y])) for x, y in combinations(range(1, 16), 2)
              if q(x) == q(y) == q(x ^ y) == 0}
    candidates = [set(p) for p in planes if len(set(p) & U) == 1]
    assert len(planes) == 6 and len(candidates) == 2
    assert candidates[0] & candidates[1] == {0}
    print("Hyperbolic singular planes =", len(planes), "transverse to fixed plane =", len(candidates))
    pairs = 0
    for omega in [(0, 2, 3, 1), (0, 3, 1, 2)]:
        for u, v in product(M, repeat=2):
            assert (alt(u, omega[v]) ^ alt(v, omega[u])) == alt(u, v)
            pairs += 1
    print("CM commutator checks =", pairs)
    primes = (17, 41, 73)
    assert all(p % 8 == 1 and all(p % d != 0 for d in range(2, int(p**0.5)+1))
               for p in primes)
    assert len({min(i, i ^ 7) for i in M}) == 4
    print("Sharp real quadratic example, radicand =", 17*41*73)

def sign_check():
    def bit(i):
        return 1 << i
    def quotient(A):
        return min(A, A ^ 15)
    def act(g, A):
        return quotient(sum(bit(g[i]) for i in M if A & bit(i)))
    ev = {0:0, **{quotient(bit(0) ^ bit(i)):i for i in (1, 2, 3)}}
    assert len(ev) == 4
    for g in S:
        for A, t in ev.items():
            assert lin(g)[t] == ev[act(g, A)]
        assert ev[quotient(act(g, 1) ^ 1)] == g[0]
    print("Projective signs: full affine action and boundary verified on", len(S), "permutations")

if __name__ == "__main__":
    residual_check()
    cm_check()
    sign_check()
