"""Finite checks for Very free curves and principal polarizations.

Python 3.9+, standard library. Run without -O. These vector-space models
exercise the node equations and the filtration quotient, not the geometry.
"""
from itertools import combinations
from math import comb
from random import Random


def rank(rows, p):
    echelon = {}
    for row in rows:
        v = [x % p for x in row]
        for j in range(len(v)):
            if v[j] == 0:
                continue
            if j in echelon:
                v = [(x - v[j]*y) % p for x, y in zip(v, echelon[j])]
            else:
                c = pow(v[j], -1, p)
                echelon[j] = [(c*x) % p for x in v]
                break
    return len(echelon)


def check_nodes(d, r, p):
    # A branch records all components containing its first tangent i.
    # The other arguments are in increasing order and exclude i.
    variables = [(i, s) for i in range(d) for s in
                 combinations([j for j in range(d) if i != j], r-1)]
    index = {x: j for j, x in enumerate(variables)}
    rows = []
    contractions = []
    for I in combinations(range(d), r):
        signed = [(index[i, tuple(t for t in I if t != i)], (-1)**j)
                  for j, i in enumerate(I)]
        v = [0]*len(variables)
        for k, s in signed:
            v[k] = s
        contractions.append(v)
        for (i,s), (j,t) in combinations(signed, 2):
            row = [0]*len(variables)
            row[i], row[j] = s, -t
            assert all((s*x[i] - t*x[j]) % p == 0 for x in contractions)
            rows.append(row)
    assert len(rows) == comb(d, 2)*comb(d-2, r-2)
    assert rank(contractions, p) == comb(d,r)
    assert len(variables)-rank(rows, p) == comb(d,r)


def nullspace(rows, n, p):
    a = [[x % p for x in v] for v in rows]
    indices = []
    for j in range(n):
        pos = len(indices)
        k = next((k for k in range(pos,len(a)) if a[k][j]), None)
        if k is None:
            continue
        a[k], a[pos] = a[pos], a[k]
        factor = pow(a[pos][j], -1, p)
        a[pos] = [factor*x % p for x in a[pos]]
        for k in range(len(a)):
            if k != pos:
                a[k] = [(x - a[k][j]*y) % p for x,y in zip(a[k],a[pos])]
        indices.append(j)
    for j in range(n):
        if j in indices:
            continue
        v = [0]*n
        v[j] = 1
        for k,i in enumerate(indices):
            v[i] = -a[k][j] % p
        yield v

def check_reduction(n, t, p, nonalternating, rng):
    # A perfect 2n-dimensional pairing in which the first n coordinates
    # are self-annihilating. Also test symmetric nonalternating forms at 2.
    def dual(v):
        w = [-x % p for x in v[n:]] + v[:n]
        if nonalternating:
            w[n] = (w[n] + v[n]) % p
        return w

    def pairs(v, w):
        return sum(x*y for x,y in zip(dual(v), w)) % p

    P = [[int(j == k) for k in range(2*n)] for j in range(n)]
    L = []
    for _ in range(t):
        # Extend L by an isotropic vector in its orthogonal complement.
        constraints = [dual(v) for v in L]
        if nonalternating:
            constraints.append([int(i == n) for i in range(2*n)])
        candidates = list(nullspace(constraints, 2*n, p))
        rng.shuffle(candidates)
        for v in candidates:
            if rank(L + [v], p) > len(L):
                break
        else:
            raise AssertionError("isotropic extension failed")
        L.append(v)
    assert all(pairs(v,w) == 0 for v in L for w in L)
    # R = L-perp. Impose those linear equations on P.
    S = [v + [0]*n for v in nullspace([dual(v)[:n] for v in L], n, p)]
    R = list(nullspace([dual(v) for v in L], 2*n, p))
    assert rank(R, p) == 2*n-t
    assert rank(S+L, p)-t == n-t
    assert all(pairs(v,w) == 0 for v in S+L for w in S+L)
    orth = list(nullspace([dual(v) for v in S+L], 2*n, p))
    assert rank(orth+S+L,p) == rank(S+L,p) == len(orth)


if __name__ == "__main__":
    rng = Random(20261230)
    a = b = 0
    for p in (2,3,5,7,11):
        for d in range(3,9):
            for r in range(2,d+1):
                check_nodes(d,r,p)
                a += 1
        for nonalternating in ([True,False] if p == 2 else [False]):
            for n in range(1,8):
                for t in range(n+1):
                    for _ in range(8):
                        check_reduction(n,t,p,nonalternating,rng)
                        b += 1
    print("Node systems checked", a)
    print("Filtration reductions checked", b)
