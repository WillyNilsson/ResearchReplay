"""Finite checks for higher.tex. Standard library only, no number-field oracle."""
from itertools import product, combinations
from random import Random

rng = Random(540013)


def walsh(a):
    """Integer evaluations on all signs of an elementary abelian group."""
    a = list(a)
    step = 1
    while step < len(a):
        for start in range(0, len(a), 2 * step):
            for i in range(start, start + step):
                x, y = a[i], a[i + step]
                a[i], a[i + step] = x + y, x - y
        step *= 2
    return a


def row(j, u):
    """Index of the sign character for a binary prefix tuple."""
    return sum(1 << (2*s + u[s]) for s in range(j))


def face_sums(table, j, extra):
    """Test every partially fixed face with the alternating integral weight."""
    count = 0
    for face in product((0, 1, None), repeat=j+1):
        choices = [(0, 1) if b is None else (b,) for b in face]
        val = sum((-1)**sum(x) * table[x] for x in product(*choices))
        free = face[1:].count(None)
        assert val % (1 << (free + extra)) == 0
        count += 1
    return count


def group_ring():
    signs = rows = faces = 0
    for j in range(1, 6):
        n = 1 << (2*j)
        us = list(product(range(2), repeat=j))
        for v in us:
            a = [0]*n
            a[0] = 1
            for s, b in enumerate(v):
                g = 1 << (2*s + b)
                a = [a[t ^ g] - a[t] for t in range(n)]
            w = walsh(a)
            for u in us:
                assert w[row(j, u)] == (-2)**j * (u == v)
                signs += 1

        for _ in range(12):
            values, differentials, encoded, bits = {}, {}, {}, {}
            sigma = rng.randrange(n)
            for p in (0, 1):
                # Exact integral version of (8), then change the lift.
                coeff = [0]*n
                for v in us:
                    bits[(p,)+v] = rng.randrange(2)
                    if bits[(p,)+v]:
                        for subset in product(range(2), repeat=j):
                            t = sum(1 << (2*s+v[s]) for s in range(j) if subset[s])
                            coeff[t] += (-1)**(j - sum(subset))
                assert sum(coeff) == 0
                lifted = walsh([(c % 2) + 2*rng.randint(-2, 2) for c in coeff])
                # A crossed homomorphism at sigma, tau and sigma*tau.
                a, b = ([rng.randrange(2) for t in range(n)] for _ in range(2))
                prod = [a[t] ^ b[t ^ sigma] for t in range(n)]
                wa, wb, wc = map(walsh, (a, b, prod))
                alpha = 1 + 2*rng.randint(-4, 4)
                for u in us:
                    z = row(j, u)
                    values[(p,)+u] = wa[z]
                    action = alpha * (-1)**bin(z & sigma).count('1')
                    differentials[(p,)+u] = wa[z] + action*wb[z] - wc[z]
                    encoded[(p,)+u] = lifted[z]
            faces += face_sums(values, j, 0)
            faces += face_sums(differentials, j, 1)
            total = sum((-1)**sum(x)*v for x, v in encoded.items())
            assert (total - (1 << j)*sum(bits.values())) % (1 << (j+1)) == 0
            rows += 1
    print("group-ring sign evaluations:", signs)
    print("weighted arbitrary-row trials:", rows, "divisibility face checks:", faces)


def add_span(space, v):
    return space | frozenset(x ^ v for x in space)


def subspaces(n):
    zero = frozenset([0])
    spaces = {zero}
    for v in range(1, 1 << n):
        spaces |= {add_span(s, v) for s in spaces if v not in s}
    return sorted(spaces, key=lambda a: (len(a), sorted(a)))


def log2(n):
    assert n > 0 and n & (n-1) == 0
    return n.bit_length()-1


def contractions():
    checked = 0
    for n in range(1, 6):
        pairs = list(combinations(range(n), 2))
        for t in range(n+1):
            # The first t coordinates are the marked subspace.
            undetected = 0
            for b in range(1 << len(pairs)):
                values = [0]*n
                pure = True
                for e, (i, j) in enumerate(pairs):
                    if (b >> e) & 1:
                        values[i] ^= 1 << j
                        values[j] ^= 1 << i
                        if j >= t:
                            pure = False
                assert all(not (v >> s) & 1 for s, v in enumerate(values))
                assert pure == (not any(values[t:]))
                undetected += pure
                checked += 1
            assert undetected == 1 << (t*(t-1)//2)
    print("exterior tests with marked coordinates:", checked)


def first_capacity():
    # Exhaust every alternating matrix up to size six.
    possibilities = set()
    for n in range(0, 7, 2):
        pairs = list(combinations(range(n), 2))
        for c in range(1 << len(pairs)):
            columns = [0]*n
            for h, (i, j) in enumerate(pairs):
                if (c >> h) & 1:
                    columns[i] ^= 1 << j
                    columns[j] ^= 1 << i
            image = [0]
            for col in columns:
                image += [x ^ col for x in image]
            f = image.count(0)
            rank = n-log2(f)
            for s in range(n+1):
                d = log2(sum((x & ((1 << s)-1)) == 0 for x in image[:1 << s]))
                t = log2(image[:1 << s].count(0))
                possibilities.add((n, rank, s, d, t))
    expected = {(n, rank, s, d, t)
                for n in range(0, 7, 2)
                for rank in range(0, n+1, 2)
                for s in range(n+1)
                for d in range(s, -1, -2)
                for t in range(min(d, n-rank)+1)
                if rank >= s+d-2*t}
    assert possibilities == expected
    print("first-form parameter tuples through dimension six:", len(expected))


def upper_factors():
    profiles = line_tests = layers = 0
    for blocks in [(1,), (2,), (3,), (4,), (5,), (1, 1), (1, 2), (2, 2),
                   (1, 3), (2, 3), (1, 1, 1)]:
        ex = [e for b in blocks for e in (b, b)]
        moduli = [1 << e for e in ex]
        vectors = list(product(*(range(m) for m in moduli)))
        indices = range(len(ex))

        def point(u):
            return tuple(((u >> i) & 1)*(moduli[i]//2) for i in indices)

        def pairs(x, u):
            return sum(x[i ^ 1] for i in indices if u & (1 << i)) % 2

        def mul(x, j):
            return tuple((x[i] << j) % moduli[i] for i in indices)

        def at_height(p, j):
            allow = sum(1 << i for i in indices if ex[i] >= j)
            return [u for u in p if (u & allow) == u]

        def level_pair(u, v, j):
            return sum((u >> i) & (v >> (i ^ 1)) & 1
                       for i in indices if ex[i] == j) % 2

        for p in subspaces(len(ex)):
            profiles += 1
            perp = [x for x in vectors if not any(pairs(x, u) for u in p)]
            rad = {point(u) for u in p}.intersection(perp)
            assert len(perp)*len(p) == len(vectors)
            logs = []
            for j in range(1, max(ex)+2):
                # Compute the quotient image by counting actual fibres.
                image = {mul(x, j-1) for x in perp}
                actual = log2(len(image))-log2(len(image & rad))
                pj, pj1 = at_height(p, j), at_height(p, j+1)
                lifted_rad = [u for u in pj
                              if not any(level_pair(u, v, j) for v in pj)]
                rad_dim = log2(len(lifted_rad))-log2(len(pj1))
                formula = (sum(max(0, e-j+1) for e in ex) - log2(len(pj))
                           - log2(len(pj1)) - rad_dim)
                assert actual == formula and actual % 2 == 0
                logs.append(actual)
                layers += 1
            if len(p) == 2:
                z = max(p)
                b = min(ex[i] for i in indices if z & (1 << i))
                expected = list(blocks)
                expected.remove(b)
                expected.append(b-1)
                assert logs == [sum(2*max(0, a-r) for a in expected)
                                for r in range(len(logs))]
                line_tests += 1
    print("symplectic restriction subspaces:", profiles, "filtered orders:", layers)
    print("height-dependent pair replacements:", line_tests)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so assertions are active")
    group_ring()
    contractions()
    first_capacity()
    upper_factors()
