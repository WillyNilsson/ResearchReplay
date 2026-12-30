"""Independent finite-field stress test of the necessary valuation inequalities.

Compute the rank of the raw jet constraints on monomials, before choosing opposite
flags. This code uses only the input data and leading orders upstairs. A modular
full-rank test certifies full rank at the tested rational configurations. The
geometric proof by flags is needed to deduce the same uniformly for all periods.
"""
from itertools import product
from math import comb, gcd, prod

A = [(1, 5, 11, 11), (5, 5, 8, 10), (2, 5, 10, 11)]
N = [(-3, -1, 2, 2), (-2, -2, 1, 3), (-3, 3, -1, 1)]
H = (1, 9, 11)
CHAR = (1, 3, 5, 9, 11, 13)


def jets(i, v, points):
    # For each imposed jet in a polynomial frame of O(m_i-1), record
    # (upstairs order of w, order of top differential plus one, functional).
    residues = [v * H[i] * a % 14 for a in A[i]]
    assert min(residues) > 0 and sum(residues) % 14 == 0
    m = 3 + sum(residues) // 14
    ans = []
    for a, n, p, r in zip(A[i], N[i], points, residues):
        e = 14 // gcd(a, 14)
        for t in range(m):
            linear = [comb(d, t) * p ** (d-t) if t <= d else 0 for d in range(m)]
            val = e * (1 + t + min(0, n)) - r // gcd(a, 14)
            ans.append((e*n, val, linear))
    return m, ans


def restrictions(v, marks, strict=True):
    sizes, jets_per_curve = zip(*(jets(i, v, marks[i]) for i in range(3)))
    tuples = list(product(*(range(m) for m in sizes)))
    rows = []
    for i, j, k in [(0,1,2), (1,2,0), (2,0,1)]:
        for a, l, x in jets_per_curve[i]:
            for b, m, y in jets_per_curve[j]:
                if a <= 0 or b >= 0:
                    continue
                # Blow up at zero ray (-b,a)/g. Its top differential has
                # order (-b*l+a*m)/g - 1. Test regularity monomial by monomial.
                val = (-b*l+a*m) // gcd(a, b) - int(strict)
                if val >= 0:
                    continue
                for d in range(sizes[k]):
                    rows.append([x[u[i]] * y[u[j]] if d == u[k] else 0 for u in tuples])
    return sizes, rows


def modular_rank(rows, p):
    echelon = {}
    for row in rows:
        for j in range(len(row)):
            a = row[j] % p
            if a == 0:
                continue
            if j in echelon:
                basis = echelon[j]
                for k in range(j, len(row)):
                    row[k] = (row[k] - a * basis[k]) % p
            else:
                inv = pow(a, -1, p)
                echelon[j] = [(n * inv) % p for n in row]
                break
    return len(echelon)


if __name__ == "__main__":
    for marks, p in [([(0,1,2,3)] * 3, 5),
                     ([(0,1,3,7), (-1,2,3,5), (1,2,-3,19)], 101)]:
        print("Marks", marks, "mod", p)
        for v in CHAR:
            sizes, rows = restrictions(v, marks)
            rank = modular_rank(rows, p)
            _, weak_rows = restrictions(v, marks, strict=False)
            weak_rank = modular_rank(weak_rows, p)
            print("  v =", v, "sizes", sizes, "equations", len(rows),
                  "rank", rank, "rank without final -1", weak_rank)
            assert rank == prod(sizes) == 120
            assert weak_rank < rank


    # Independent tabulation from raw orders plus one and absolute pole orders.
    from fractions import Fraction
    for v in CHAR:
        L, U, sizes = [], [], []
        for i in range(3):
            m, vals = jets(i, v, marks[i])
            sizes.append(m)
            L.append(sorted([Fraction(l,a) for a,l,_ in vals if a<l<0]))
            U.append(sorted([Fraction(l,a) for a,l,_ in vals if 0<l<a]))
        assert U == L[1:] + L[:1]
        print("v",v,"84*U",[[int(84*x) for x in u] for u in U])
        cuts = []
        for t in product(*(range(m) for m in sizes)):
            if not all(t[i] == t[i-1]+sizes[i]-5 for i in range(3)):
                continue
            repeated = [i+1 for i,k in enumerate(t) if 0<k<4 and U[i][k-1]==U[i][k]]
            assert repeated
            cuts.append((t,repeated))
        print("equality positions and failed indices", cuts)
        assert len(cuts)==4

