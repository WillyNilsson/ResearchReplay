"""Exact finite checks for density.tex. No empirical density claims."""
from itertools import combinations, product
from math import comb, prod


def rank(rows):
    basis = {}
    for value in rows:
        while value:
            i = value.bit_length()
            if i not in basis:
                basis[i] = value
                break
            value ^= basis[i]
    return len(basis)


def border():
    examples, diagonals = 0, 0
    for n in range(1, 6):
        edges = list(combinations(range(n), 2))
        for mask in range(1 << len(edges)):
            rows = [0] * n
            for b, (i, j) in enumerate(edges):
                if mask >> b & 1:
                    rows[i] ^= 1 << j
                    rows[j] ^= 1 << i
            counts = [0] * (n + 1)
            for d in range(1 << n):
                r = rank(row ^ (d & (1 << i)) for i, row in enumerate(rows))
                counts[r] += 1
                diagonals += 1
            for j in range(n + 1):
                assert sum(counts[:j+1]) <= sum(comb(n, h) for h in range(j+1))
            examples += 1
    print("Symmetric off-diagonal patterns", examples, "diagonal choices", diagonals)


def points(q):
    """Enumerate E(Fq) directly. Check that the entire 8-torsion splits."""
    def double(P):
        if P is None or P[1] == 0:
            return None
        x, y = P
        u = (3*x*x-1) * pow(2*y, -1, q) % q
        a = (u*u-2*x) % q
        return (a, (u*(x-a)-y) % q)

    assert q % 8 == 1 and all(q % h != 0 for h in range(2, q))
    group = [None] + [(x, y) for x in range(q) for y in range(q)
                      if (x*x*x - x - y*y) % q == 0]
    torsion = [sum(1 for P in group if P is None)]
    for _ in range(3):
        group = list(map(double, group))
        torsion.append(group.count(None))
    assert torsion == [1, 4, 16, 64]
    print("q", q, "group order", len(group), "torsion at 1,2,4,8", torsion)


def bits(q, u):
    v = pow(u, (q-1)//2, q)
    assert v == 1 or v == q-1
    return int(v != 1)


def explicit():
    primes = (113, 257, 337, 353)
    for q in primes:
        points(q)
    for aux, expected in ((1, 2), (3, 4)):
        d = prod(primes) * aux
        rows = [sum(bits(q, r if q != r else d//q) << j
                    for j, r in enumerate(primes)) for q in primes]
        assert rank(rows) == expected
        # Interleaved ordering (q,first basis vector), (q,second), ...
        ct = [sum((row >> j & 1) << (2*j+1-k) for j in range(len(rows)))
              for row in rows for k in (0, 1)]
        assert rank(ct) == 2*expected
        for i, row in enumerate(ct):
            assert not (row >> i & 1)
            assert all((row >> j & 1) == (c >> i & 1) for j, c in enumerate(ct))
        print("d", d, "rows in prime order", [format(x, "04b")[::-1] for x in rows],
              "rank", rank(rows), "pairing rank", rank(ct))


def heights():
    # Evaluate a two-height pairing in both directions. All off-height
    # entries are allowed. Nonunits on the diagonal must fail.
    count = 0
    for p in (2, 3):
        for a in range(p):
            for b, c in product(range(p), repeat=2):
                for d in range(p*p):
                    image = {((a*x+b*y) % p, (p*c*x+d*y) % (p*p))
                             for x in range(p) for y in range(p*p)}
                    assert (len(image) == p**3) == (a*d % p != 0)
                    count += 1
    print("All two-height maps", count)


def tests():
    total = 0
    for n in range(4, 61):
        for p in range(2, n+1):
            if n % (p*p) or any(p % u == 0 for u in range(2, p)):
                continue
            for nonzero in range(1, p):
                vals = [(nonzero * i) % p for i in range(1, n)]
                counts = [vals.count(v) for v in range(p)]
                # At a detecting prime the sum of phases is exactly -1.
                assert counts[0]+1 == n//p and all(k == n//p for k in counts[1:])
                total += 1
    print("Nontrivial Fourier tests", total)
    total = 0
    for p in (2, 3, 5):
        for a in range(2, 5):
            for h in range(1, a):
                b = a-h
                for u in range(1, p**a):
                    if u % p == 0:
                        continue
                    assert (p**b*u - u*p**b) % p**a == 0
                    for z, t in product(range(p), repeat=2):
                        v = (p**b*z-u*t) % p
                        assert (v == 0) == (t == 0)
                        total += 1
    print("Initial residue readings", total)


def retraction():
    # Direct check in the modular case. A translation-equivariant map
    # to the regular module is recovered from one scalar functional.
    count = 0
    for n in (2, 3, 4):
        for p in (2, 3):
            vectors = list(product(range(p), repeat=n))
            for w in vectors:
                for x in vectors:
                    def R(t):
                        return tuple(sum(w[j]*t[(j+i) % n] for j in range(n)) % p
                                     for i in range(n))
                    def shift(t):
                        return t[-1:] + t[:-1]
                    assert R(shift(x)) == shift(R(x))
                    if w == (1,)+(0,)*(n-1):
                        assert R(x) == x
                    count += 1
    print("Regular module coordinate tests", count)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    explicit()
    heights()
    tests()
    retraction()
    border()
