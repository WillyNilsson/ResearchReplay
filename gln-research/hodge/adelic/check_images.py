"""Small exact checks for images.tex, using only the Python standard library."""
from itertools import combinations, product
from math import comb


def rank_binary(rows):
    pivots = {}
    for value in rows:
        while value:
            i = value.bit_length()-1
            if i not in pivots:
                pivots[i] = value
                break
            value ^= pivots[i]
    return len(pivots)


def e6():
    edges = [(0, 1), (1, 2), (2, 3), (3, 4), (2, 5)]

    def q(v):
        return (bin(v).count("1") + sum((v >> i) & (v >> j) & 1
                                        for i, j in edges)) % 2

    def pairing(v, w):
        return q(v ^ w) ^ q(v) ^ q(w)

    basis = {1 << i for i in range(6)}
    assert rank_binary(sum(pairing(v, 1 << j) << j for j in range(6))
                       for v in basis) == 6
    orbit = basis.copy()
    sizes = [len(orbit)]
    while True:
        new = {v ^ w for v, w in combinations(orbit, 2) if pairing(v, w)}
        if new <= orbit:
            break
        orbit |= new
        sizes.append(len(orbit))
    assert orbit == {v for v in range(64) if q(v)}
    assert sizes == [6, 11, 20, 33, 36]
    print("E6 closure sizes", sizes)


def lie(n, arf):
    # The two quadratic refinements in standard hyperbolic coordinates.
    def q(v):
        odd = sum(1 << i for i in range(0, n, 2))
        return (bin(v & (v >> 1) & odd).count("1")
                + arf*((v & 1) + ((v >> 1) & 1))) % 2

    def candidates():
        # Full n-by-n symmetric arrays encoded as binary integers.
        # Supports of size <=4 already suffice for these examples.
        for size in range(1, 5):
            for indices in combinations(range(n), size):
                v = sum(1 << i for i in indices)
                if q(v):
                    yield sum(v << (n*i) for i in indices)
    rank = rank_binary(candidates())
    assert rank == n*(n+1)//2, (n, arf, rank)
    return rank


def sextic():
    # Order of coefficients is x0^6, x1^5 x0, x2^5 x1, x3^5 x2, x0^5 x3.
    a = (-675, 351, 1, 1, -845)
    assert tuple(c % 169 for c in a) == (1, 13, 1, 1, 0)
    assert tuple(c % 25 for c in a) == (0, 1, 1, 1, 5)
    assert len({pow(13, j, 125) for j in range(100)}) == 100
    assert 5**4 - 1 == 624 and 624 % 5 and 624//6 == 104
    assert 104 % 8 == 0 and 104 % 16 != 0
    assert (13*5)**2 == 4225 and comb(9, 3) == 84
    print("Sextic congruences and local orders passed.")


def evaluation_test():
    # Verify a separating polynomial for each point of every 4-set in P^3(F_3).
    q = 3
    points = [v for v in product(range(q), repeat=4) if next((a for a in v if a), 0) == 1]
    assert len(points) == 40
    nonzeros = []
    for x in points:
        mask = sum((sum(a*b for a, b in zip(x, l)) % q != 0) << j
                   for j, l in enumerate(points))
        nonzeros.append(mask)
    count = 0
    for masks in combinations(nonzeros, 4):
        for i, mask in enumerate(masks):
            # For each other point find a hyperplane through it avoiding this point.
            # Multiply the three resulting linear forms and repeat one for degree 4.
            assert all(mask & ~other for j, other in enumerate(masks) if i != j)
        count += 1
    assert count == comb(40, 4)
    print(f"{count:,} four-point interpolation tests in P^3(F_3).")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that the checks are enabled.")
    e6()
    for n in (6, 8, 10, 12, 20):
        print(f"dimension {n}, symmetric ranks", [lie(n, a) for a in (0, 1)])
    sextic()
    evaluation_test()
