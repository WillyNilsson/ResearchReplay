"""Finite tests for three steps in functor.tex. Python 3, no dependencies.

These counts and polynomial identities check discrete models only.
They cannot certify a geometric argument, a descent theorem or its novelty.
"""
from itertools import product
from math import comb


def rank_count(rows, cols, rank, q):
    """Count matrices of fixed rank by factorization through a basis."""
    val = 1
    div = 1
    for i in range(rank):
        val *= (q**rows - q**i) * (q**cols - q**i)
        div *= q**rank - q**i
    assert val % div == 0
    return val // div


def binary_rank(rows):
    pivots = {}
    for value in rows:
        while value:
            pivot = value.bit_length()
            if pivot not in pivots:
                pivots[pivot] = value
                break
            value ^= pivots[pivot]
    return len(pivots)


def jet_counts():
    cases = 0
    for rows, cols in [(2, 1), (3, 2), (4, 3), (2, 3)]:
        counts = [0] * (1 + min(rows, cols))
        for matrix in product(range(2**cols), repeat=rows):
            counts[binary_rank(matrix)] += 1
            cases += 1
        assert counts == [rank_count(rows, cols, r, 2) for r in range(len(counts))]
    # A zero 2-by-1 value contributes two conditions. A deficient 2-by-3
    # derivative contributes two more. Over a finite field count the actual
    # bad jets, which include lower strata.
    assert sum(rank_count(2, 3, i, 2) for i in range(2)) == 22
    for q in (2, 3, 5, 7, 11):
        for r in range(2, 17):
            counts = [rank_count(r, r - 1, i, q) for i in range(r)]
            assert sum(counts) == q ** (r * (r - 1))
            for rank in range(r - 1):
                codim = (r - rank) * (r - 1 - rank)
                if rank == r - 2:
                    assert codim == 2 and codim + (2 - 1) * (3 - 1) == 4
                else:
                    assert codim >= 6
    return cases


def signs():
    # Order the four corner blocks by rows, then by columns. These are
    # labels of basis vectors of the associated graded.
    cases = 0
    for a, b, c, d in product(range(7), repeat=4):
        seq = list(range(a + b + c + d))
        by_cols = seq[:a] + seq[a+b:a+b+c] + seq[a:a+b] + seq[a+b+c:]
        inversions = sum(x > y for i, x in enumerate(by_cols) for y in by_cols[i+1:])
        assert inversions == b * c
        for p in (2, 3, 5, 7):
            assert pow((-1) ** inversions, p**3, p) == ((-1) ** inversions) % p
        cases += 1
    return cases


def nilpotents():
    # In R=F_p[t]/(t^m), enumerate every unit with constant term one and
    # compute its q-th power by repeated multiplication in that ring.
    cases = 0
    for p, limit in [(2, 10), (3, 7), (5, 5), (7, 4)]:
        for m in range(2, limit + 1):
            q = p
            while q < m:
                q *= p
            for tail in product(range(p), repeat=m - 1):
                base = (1,) + tail
                a = (1,) + (0,) * (m-1)
                for _ in range(q):
                    a = tuple(sum(a[i] * base[j-i] for i in range(j+1)) % p
                              for j in range(m))
                assert a == (1,) + (0,) * (m-1)
                cases += 1
        # If the test ring varies with q the same conclusion can fail.
        # In F_p[t]/(t^(q+1)), (1+t)^q=1+t^q is nontrivial p-torsion.
        for n in range(1, 5):
            q = p**n
            assert all(comb(q, i) % p == 0 for i in range(1, q))
            assert q < q + 1 <= q * p
    return cases


if __name__ == "__main__":
    print("Binary matrices checked", jet_counts())
    print("Determinant block orders checked", signs())
    print("Principal units checked", nilpotents())
