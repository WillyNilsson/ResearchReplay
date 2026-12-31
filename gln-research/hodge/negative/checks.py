"""Finite rank tests of the common-kernel assertion. Standard library only."""
from itertools import combinations, product
from random import Random

P = 101

def insert(rows, v):
    """Incremental elimination over F_P. The original rows are integral."""
    while v:
        j = min(v)
        if j not in rows:
            c = pow(v[j], -1, P)
            rows[j] = {i: (c*x) % P for i, x in v.items()}
            return
        c = v[j]
        for i, x in rows[j].items():
            y = (v.get(i, 0) - c*x) % P
            if y:
                v[i] = y
            else:
                v.pop(i, None)

def test(g, length):
    rng = Random(1977 + g*10 + length)
    rank = (2*g)**length
    rows = {}
    factors = list(range(length))
    # Symplectic contractions on each ordered pair with first index smaller.
    for i, j in combinations(factors, 2):
        for other in product(range(2*g), repeat=length-2):
            w = list(other)
            w.insert(i, 0)
            w.insert(j, 0)
            row = {}
            for a in range(g):
                w[i], w[j] = a, a+g
                row[tuple(w)] = 1
                w[i], w[j] = a+g, a
                row[tuple(w)] = P-1
            insert(rows, row)
    harmonic = rank - len(rows)
    # Each [1|Y] has Lagrangian kernel over Q since Y is symmetric.
    for trial in range(1, 150):
        Y = [[0]*g for _ in range(g)]
        for a in range(g):
            for b in range(a+1):
                Y[a][b] = Y[b][a] = rng.randrange(1, P)
        for out in product(range(g), repeat=length):
            row = {(): 1}
            for a in out:
                row = {w+(b,): (x*c) % P for w,x in row.items()
                       for b,c in [(a,1)]+[(g+i,y) for i,y in enumerate(Y[a])]}
            insert(rows, row)
        if len(rows) == rank:
            break
    assert len(rows) == rank
    print(g, length, harmonic, trial, rank)

if __name__ == "__main__":
    print("genus length nullity_mod_P_after_contractions planes full_rank")
    for g, maximum in [(1, 6), (2, 4), (3, 3)]:
        for length in range(1, maximum+1):
            test(g, length)
