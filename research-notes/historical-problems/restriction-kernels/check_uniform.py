"""Finite checks for uniform.tex. Uses only the Python standard library."""
from itertools import combinations, permutations, product
from random import Random


def rank(vectors):
    basis = {}
    for x in vectors:
        while x:
            t = x.bit_length()
            if t not in basis:
                basis[t] = x
                break
            x ^= basis[t]
    return len(basis)


def cochains():
    """Regular-module translations, coinduction and first moments."""
    rng = Random(737109)
    rows = 0
    for d in (1, 2, 3):
        q = 1 << d

        def shift(a, x):
            return sum(((x >> i) & 1) << (i ^ a) for i in range(q))

        # Entries are the prefix coordinate, delta, Phi and Psi.
        def mul(x, y):
            a, b, u, v = x
            c, e, w, z = y
            return a ^ c, b ^ e, u ^ shift(a, w), v ^ shift(a, z ^ (b*w))

        def inv(x):
            a, b, u, v = x
            return a, b, shift(a, u), shift(a, v ^ (b*u))

        def pick():
            return rng.randrange(q), rng.randrange(2), rng.randrange(1 << q), rng.randrange(1 << q)

        section = [(0, 0, 0, 0)]
        section += [(g, rng.randrange(2), 0, rng.randrange(1 << q)) for g in range(1, q)]

        def induce(x):
            result = 0
            for g, sg in enumerate(section):
                a = mul(mul(inv(sg), x), section[g ^ x[0]])
                assert a[0] == 0
                assert (a[2] & 1) == ((x[2] >> g) & 1)
                result |= ((a[3] ^ (sg[1]*a[2])) & 1) << g
            return result

        # A separate delta, now the augmentation of a regular cocycle.
        def aug(x):
            return bin(x[2]).count("1") % 2

        def moment(x):
            result = x[0]*aug(x)
            for i in range(q):
                if (x[2] >> i) & 1:
                    result ^= i
            return result

        for _ in range(3000):
            x, y = pick(), pick()
            z = mul(x, y)
            assert induce(z) == induce(x) ^ shift(x[0], induce(y) ^ (x[1]*y[2]))
            assert moment(x) ^ moment(y) ^ moment(z) == (aug(x)*y[0])
            # Additional power of two in the differential (coefficientwise).
            for i in range(q):
                def bit(u, h):
                    return (u >> h) & 1

                k = i ^ x[0]
                linear = bit(x[2], i) + bit(y[2], k) - bit(z[2], i)
                psi = bit(x[3], i) + (-1)**x[1]*bit(y[3], k) - bit(z[3], i)
                extra = ((-1)**x[1]-1)*bit(y[2], k) - 2*psi
                assert linear % 2 == 0 and extra % 4 == 0
                rows += 1
    print("induced cup, sign and first-moment coordinate checks:", rows)


def pairing():
    """Check d of the global two-cochain, including the pointwise product."""
    # Scalar components suffice by bilinearity. x=(delta,Lambda,beta,Delta,Q).
    def mul(x, y):
        return (x[0]^y[0], x[1]^y[1], x[2]^y[2],
                x[3]^y[3]^(x[0]*y[1]), x[4]^y[4]^(x[0]*y[2]))

    def cup(x, y):
        return x[3]*y[2] ^ x[1]*y[4] ^ (x[0]*x[1])*y[2]

    count = 0
    for x, y, z in product(list(product(range(2), repeat=5)), repeat=3):
        assert cup(y, z)^cup(mul(x, y), z)^cup(x, mul(y, z))^cup(x, y) == 0
        count += 1
    print("two-cocycle triples:", count)


def detectors():
    n = 0
    for e1, e2 in permutations([1, 2, 3], 2):
        vs = [0, e1, e2, e1 ^ e2]
        outputs = set()
        for u, v, w in product(range(4), repeat=3):
            y = (u ^ (e1*(vs.index(u) >> 1)) ^ v,
                 u ^ (e2*(vs.index(v) & 1)) ^ w, v ^ w)
            outputs.add(y)
            if y[0] == y[1] and y[2] == 0:
                t = vs.index(y[0])
                assert (u, v, w) == (e1*(t & 1), e2*(t >> 1), e2*(t >> 1))
            n += 1
        assert len(outputs) == 64
    print("chain inputs on ordered bases:", n)
    dims = []
    for r in range(1, 7):
        def detector(i, t, j, s):
            x, y = t << (2*i), s << (2*j)
            return sum(((((x >> a) & (y >> b)) ^ ((y >> a) & (x >> b))) & 1) << k
                       for k, (a, b) in enumerate(combinations(range(2*r), 2)))
        actual = rank(detector(i, t, j, s) for i in range(r) for j in range(r)
                      for t, s in permutations((1, 2, 3), 2))
        assert actual == r*(2*r-1)
        dims.append(actual)
    print("exterior detector ranks:", dims)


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


def upper():
    """Compare graded pair replacement against enumeration of the quotient."""
    marks = replaced = 0
    for blocks in [(1,), (2,), (3,), (4,), (5,), (1, 1), (1, 2),
                   (1, 3), (2, 2), (2, 3), (1, 1, 1), (1, 1, 2)]:
        ex = [e for b in blocks for e in (b, b)]
        dims = range(len(ex))
        mod = [1 << e for e in ex]
        vectors = list(product(*(range(m) for m in mod)))

        def top(z):
            return tuple(((z >> i) & 1)*(mod[i]//2) for i in dims)

        def dual(x):
            return sum((x[i ^ 1] & 1) << i for i in dims)

        def pairing(x, y):
            return bin(x & y).count("1") & 1

        indexed = [(vec, dual(vec)) for vec in vectors]
        for p in subspaces(len(ex)):
            expected = []
            for a in range(1, max(ex)+1):
                prev = sum(1 << i for i in dims if ex[i] < a)
                level = sum(1 << i for i in dims if ex[i] == a)
                graded = {z & level for z in p if not z & prev}
                orth = [dual([(x >> i) & 1 for i in dims]) for x in graded]
                radical = [x for x in graded if not any(pairing(x, y) for y in orth)]
                h = log2(len(radical))
                s = (log2(len(graded))-h)//2
                assert h+2*s == log2(len(graded)) and s+h <= blocks.count(a)
                expected += [a]*(blocks.count(a)-s-h) + [max(a-2, 0)]*s + [a-1]*h
                replaced += s+h

            perp = {vec for vec, dualvec in indexed if not any(pairing(dualvec, z) for z in p)}
            rad = perp & {top(z) for z in p}
            for r in range(max(ex)+1):
                image = {tuple((x[i] << r) % mod[i] for i in dims) for x in perp}
                length = log2(len(image))-log2(len(image & rad))
                assert length == 2*sum(max(0, e-r) for e in expected)
            marks += 1
    print("marked subspaces:", marks, "pair replacements:", replaced)


def graphs():
    """Test products for every generating image and the physical doubling."""
    rng = Random(37801)
    identity = 9  # little-endian binary columns
    images = physical = 0

    def apply(t, v):
        return ((t & 3)*(v & 1)) ^ ((t >> 2)*(v >> 1))

    def mul(t, w):
        return apply(t, w & 3) | (apply(t, w >> 2) << 2)

    def invertible(t):
        return len({apply(t, i) for i in range(4)}) == 4

    def check_one(b0, b1, b2, b3, result):
        lab = [b0]
        edges = set()
        out = 0
        for b in (b2, b1, b3):
            nxt = len(lab)
            for _ in range(2):
                v = len(lab)
                edges.update([(out, v), (v, v+1)])
                lab.extend([0, b])
            out = nxt
        assert len(lab) == 13
        n = len(lab)*2
        bits = [set() for _ in range(n)]
        for a, ta in enumerate(lab):
            if (ta ^ (ta >> 3)) & 1:
                bits[2*a+1].add(2*a)
            for c in range(a+1, len(lab)):
                cross = rng.randrange(2) if ta and lab[c] else 0
                for i, j in product(range(2), repeat=2):
                    bit = (a, c) in edges and i == j
                    if bit:
                        bits[2*a+i].add(2*c+j)
                    if bit ^ cross:
                        bits[2*c+j].add(2*a+i)

        def system(x):
            y = 0
            for i, neighbors in enumerate(bits):
                u = (x >> (2*i)) & 3
                r = apply(lab[i//2], u)
                for j in neighbors:
                    r ^= u ^ ((x >> (2*j)) & 3)
                y |= r << (2*i)
            return y

        assert rank(system(1 << i) for i in range(2*n)) == 2*n
        for v in range(1, 4):
            value = next(x for x in range(4) if apply(b0, x) == v)
            vals = [value]
            for b in (b2, b1, b3):
                new = value ^ apply(b, value)
                vals.extend([new, value]*2)
                value = new
            assert vals[out] == apply(result, v)
            x = sum((u*5) << (4*a) for a, u in enumerate(vals))
            assert system(x) == v*5

    for space in subspaces(4):
        alg = set(space) | {identity}
        while True:
            new = alg | {x ^ y for x in alg for y in alg} | {mul(x, y) for x in alg for y in alg}
            if new == alg:
                break
            alg = new
        if len(alg) != 16:
            continue
        images += 1
        b0 = min(t for t in space if invertible(t))
        b1 = min(t for t in space if t != identity and not invertible(t ^ identity))
        inv = next(w for w in range(16) if mul(b0, w) == identity)
        outputs = set()
        for b2, b3 in product(sorted(space), repeat=2):
            r = mul(b3 ^ identity, mul(b1 ^ identity, mul(b2 ^ identity, inv)))
            assert not invertible(r)
            outputs.add(r)
            check_one(b0, b1, b2, b3, r)
            physical += 1
        assert rank(outputs) == 4
    print("generating images:", images, "doubled graphs with root tests:", physical)


def shears():
    count = 0
    for a, b in combinations(range(1, 10), 2):
        l, h = 1 << a, 1 << b
        c = h//l

        def form(x, y):
            return (c*(x[0]*y[1]-x[1]*y[0])+x[2]*y[3]-x[3]*y[2]) % h

        def shear(x):
            u, v, w, z = x
            return u, (v-z) % l, (w+c*u) % h, z

        unit = [tuple(int(i == j) for i in range(4)) for j in range(4)]
        for x, y in product(unit, repeat=2):
            assert form(shear(x), shear(y)) == form(x, y)
            count += 1
        for i, u in enumerate(unit):
            n = l if i < 2 else h
            top = tuple(t*(n//2) for t in u)
            assert shear(top) == ((l//2, 0, h//2, 0) if i == 0 else top)
    print("mixed-exponent shear matrix entries:", count)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so assertions are active")
    cochains()
    pairing()
    detectors()
    graphs()
    shears()
    upper()
