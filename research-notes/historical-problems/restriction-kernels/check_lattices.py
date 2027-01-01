"""Finite checks for the lattice and rank formulas. Python 3.10+."""
from itertools import combinations
from math import gcd


def require(ok, label):
    if not ok:
        raise AssertionError(label)


def sign(x, y):
    return 1-2*((x & y).bit_count() & 1)


def minor(matrix, cols):
    # Fraction-free Bareiss elimination, with row swaps.
    m = [[row[j] for j in cols] for row in matrix]
    last = direction = 1
    for i in range(len(m)-1):
        if not m[i][i]:
            for j in range(i+1, len(m)):
                if m[j][i]:
                    direction *= -1
                    m[j], m[i] = m[i], m[j]
                    break
            else:
                return 0
        for j in range(i+1, len(m)):
            for k in range(i+1, len(m)):
                q, r = divmod(m[i][i]*m[j][k]-m[j][i]*m[i][k], last)
                require(not r, "non-integral pivot")
                m[j][k] = q
        last = m[i][i]
    return direction * m[-1][-1] if m else 1


def index(h, rows):
    """Integer index via the gcd of maximal minors of the character rows."""
    matrix = [[sign(r, j) for j in range(h)] for r in rows]
    return gcd(*(minor(matrix, cols) for cols in combinations(range(h), len(rows))))


def ideal(h, absent):
    # The kernel over the projection onto absent characters has index
    # given by this ratio, by the index formula for an exact sequence.
    q, r = divmod(index(h, [0]+absent), index(h, absent))
    require(r == 0 and h % q == 0, "index quotient")
    return q


def spectra(h):
    # Enumerate reachable Fourier data modulo h by summing columns.
    # An absent reading divisible by h can be removed exactly by
    # subtracting a multiple of that sign vector, preserving augmentation.
    seen = {(0,)*h}
    for g in range(h):
        col = [sign(r, g) for r in range(h)]
        seen = {tuple((v[j]+a*col[j]) % h for j in range(h))
                for v in seen for a in range(h)}
    return seen


def subspaces(h):
    result = {frozenset([0])}
    for g in range(1, h):
        result |= {a | frozenset(x ^ g for x in a) for a in result}
    return result


def indices(a):
    h = 2**a
    data = spectra(h)
    subs = subspaces(h)
    hist = {}
    for mask in range(2**(h-1)):
        absent = [r for r in range(1, h) if mask >> (r-1) & 1]
        q = ideal(h, absent)
        actual = {v[0] for v in data if all(v[r] == 0 for r in absent)}
        require(actual == set(range(0, h, q)), (a, mask, q))
        require((q == 1) == (not absent), "full test")
        require((q == h) == (len(absent) == h-1), "zero test")
        for u in subs:
            if u.isdisjoint(absent):
                require(h % (q*len(u)) == 0, "active subspace")
            if u.issubset({0, *absent}):
                require(q % len(u) == 0, "absent subspace")
        active = sorted(set(range(1, h))-set(absent))
        require(q*ideal(h, active) == h, "complement")
        require(1+len(active) >= h//q, "size")
        if 2*(1+len(active)) < 3*(h//q):
            require(any(u.isdisjoint(absent) and len(u) == h//q for u in subs), "gap")
        if active:
            require((h//q == 2) == any(all(sign(r, x) == -1 for r in active)
                                        for x in range(h)), "affine")
        hist[q] = hist.get(q, 0) + 1
    print("dimension", a, "spectra", len(data), "ideal generators", dict(sorted(hist.items())))


def repeat(a):
    n = 2**a
    count = 0
    for hsub in subspaces(n):
        cosets = {tuple(sorted(v ^ w for w in hsub)) for v in range(n)}
        h = len(cosets)
        for coset in sorted(cosets):
            for j in range(h):
                # n times the repetition of j z_D with identity at coset.
                vec = [j*(n*(g in coset)-n//h) for g in range(n)]
                require(sum(vec) == 0, "augmentation")
                # Subtract its proposed multiple of n z_V.
                r = j*(n//h)
                require(all((x-r*(n*(g == 0)-1)) % n == 0
                            for g, x in enumerate(vec)), "weight congruence")
                count += 1
    print("repeat dimension", a, "congruences", count)


def five():
    active = {1, 2, 4, 8, 15}
    require(all((a ^ b) not in active for a, b in combinations(active, 2)), "plane")
    absent = sorted(set(range(1, 16)) - active)
    w4 = [1-sum(sign(x, y) for y in active) for x in range(16)]
    require(all(w % 4 == 0 for w in w4), "integral example")
    w = [z//4 for z in w4]
    require(sum(w) == 4 and {3, 5, 6}.issubset(absent), "example bounds")
    require(all(not sum(w[g]*sign(g, r) for g in range(16))
                for r in absent), "support")
    require(ideal(16, absent) == 4, "index")
    print("five active signs in dimension 4, no active plane, ideal generator 4")


if __name__ == "__main__":
    for dim in range(4):
        indices(dim)
    for dim in range(7):
        repeat(dim)
    five()
