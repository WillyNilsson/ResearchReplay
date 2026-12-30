"""Enumerate all abstract multiplicity patterns for a quintic fourfold."""
from collections import defaultdict
from itertools import combinations_with_replacement

# Each triple stores K-rank, K-endomorphism dimension, and an isogeny index.
TYPES = [(0,0,0)] + [(r,e,i) for r in (2,3) for e in (1,r) for i in range(3)]
B = {0:2,2:1,3:0}
LETTER = {0:"F",2:"D",3:"S"}


def rank(rows):
    total = 64
    for i,j,k in [(0,1,2),(2,0,1),(1,2,0)]:
        a,b,c = rows[i],rows[j],rows[k]
        hom = a[1]*(a==b) + B[a[0]]*B[b[0]] + int(a[0]==b[0]==0)
        q = a[1]*int(a==b and a[0]==2)
        total += 16*hom + 4*q*B[c[0]] + 8*int(c[0]==0)*B[a[0]]*B[b[0]]
    return total


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    results = defaultdict(set)
    for rows in combinations_with_replacement(TYPES,3):
        letters = "".join(LETTER[x[0]] for x in rows)
        results[letters].add(rank(rows))
    for letters, values in results.items():
        print(letters, sorted(values))
    ranks = sorted(set.union(*results.values()))
    assert ranks == [64,80,96,112,132,144,152,172,176,200,208,232,240,400]
    print("Primitive rank possibilities", ranks)


if __name__ == "__main__":
    main()
