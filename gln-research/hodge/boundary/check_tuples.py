"""Finite checks for the special orthogonal examples in the paper.

Willy Nilsson with substantial AI assistance. Research draft. No priority claim.
The test works on the quotient modulo p and uses exact character exponents.
It checks the examples in the dimensions specified below. It does not check the
minimality proof, local realizability or any arithmetic comparison theorem.
"""

from itertools import product


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def example(p, d):
    modulus = 4 if p == 2 else p
    points = list(product(range(p), repeat=d))
    forms = [v for v in points if next((a for a in v if a), 0) == 1]
    expected = (p**d - 1) // (p - 1)
    assert len(forms) == expected
    # In each plane the characters have exponents +/- the chosen row.
    # No plane has a self-dual character on all d standard generators.
    assert all(any(2 * a % modulus for a in v) for v in forms)
    # A character is self-dual on a list iff its square is trivial on the
    # entries. This depends only on the list after reduction modulo p.
    kernels = []
    for x in points:
        mask = 0
        for i, v in enumerate(forms):
            self_dual = 2 * dot(x, v) % modulus == 0
            assert self_dual == (dot(x, v) % p == 0)
            if self_dual:
                mask |= 1 << i
        kernels.append(mask)
    # Counts of all ordered lists, grouped by the common valid planes.
    full = (1 << len(forms)) - 1
    counts = {full: 1}
    tested = 0
    for length in range(1, d + 1):
        next_counts = {}
        for active, count in counts.items():
            for new in kernels:
                valid = active & new
                next_counts[valid] = next_counts.get(valid, 0) + count
        counts = next_counts
        assert sum(counts.values()) == p ** (length * d)
        tested += sum(counts.values())
        if length < d:
            assert 0 not in counts
        else:
            assert all(1 << i in previous for i in range(len(forms)))
            # Exactly the bases have no correcting reflection.
            bases = 1
            for i in range(d):
                bases *= p**d - p**i
            assert counts[0] == bases
        previous = counts
    print(f"p={p}, k={d-1}, orthogonal dimension {2*expected}, {tested:,} lists")
    return tested


if __name__ == "__main__":
    total = sum(example(p, d) for p, top in [(2, 6), (3, 5), (5, 3)]
                for d in range(2, top + 1))
    print(f"Ordered lists accounted for by exact counting: {total:,}")
