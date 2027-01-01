"""Exact finite checks for Prescribing Tate--Shafarevich restriction kernels.
Use python3 -I check_leaves.py with Python 3.10+ and no dependencies.
"""
from itertools import product
from math import gcd, isqrt, prod


def require(ok, *info):
    if not ok:
        raise AssertionError(info)


def transvections(p):
    # L - u L u^{-1}, u upper triangular unipotent, on all 2x2 matrices.
    u = (1, 1, 0, 1)
    inv = (1, -1, 0, 1)

    def mul(x, y):
        return tuple(sum(x[2*i+k]*y[2*k+j] for k in (0, 1)) % p
                     for i in (0, 1) for j in (0, 1))

    image = set()
    for x in product(range(p), repeat=4):
        z = mul(mul(u, x), inv)
        image.add(tuple((a-b) % p for a, b in zip(x, z)))
    require(image == {(a, b, 0, -a % p) for a, b in product(range(p), repeat=2)}, p)
    print("transvection p", p, "image size", len(image))


def conjugation():
    # The index-two lattice L={(x,y): x=y mod 2}. Matrices preserving it
    # are tested on both generators. Check [g,tau]L in mL in both levels.
    count = 0
    for a, b, c, d in product(range(16), repeat=4):
        if not (a*d-b*c) % 2 or (a+b-c-d) % 2:
            continue
        for m in (4, 8):
            def contained(x, y):
                return x % m == y % m == 0 and (x-y) % (2*m) == 0
            test = all(contained(-2*b*t, 2*c) for t in (1, -1))
            pred = b % (m//2) == c % (m//2) == 0 and (b-c) % m == 0
            require(test == pred, m, (a, b, c, d))
            count += 1
    print("commutator tests", count)


def branches():
    sq = lambda t: t >= 0 and isqrt(t)**2 == t
    real = one = 0
    for b in range(2, 400):
        for a in range(1, b):
            if sq(a*b) and sq(b*(b-a)):
                # Normalize away the scale, including squarefree twists.
                h0 = b
                m0, n0 = isqrt(a*b), isqrt(b*(b-a))
                g = gcd(h0, gcd(m0, n0))
                h, m, n = h0//g, m0//g, n0//g
                require(m*m+n*n == h*h and gcd(m, n) == 1, m, n, h)
                require(not sq(m*h*n*h), a, b)
                for l in (m, n):
                    disc = (h+l)**2*((h+l)**2-(h-l)**2)
                    require(sq(disc*h*l), disc, h, l)
                real += 1
    for r in range(1, 150):
        for a in range(1-2*r, 2*r):
            u, v = a-2*r, a+2*r
            first, second = u*(u-v), v*(v-u)
            require(sq(first*second) == sq(4*r*r-a*a), r, a)
            one += 1
    print("two outer quotients split", real, "one-real-root tests", one)


def wreath(degrees):
    # Generate by adjacent swaps at individual tree vertices. Test every
    # subset containing the first leaf against the full permutation group.
    n = prod(degrees)
    gens, expected = [], {1}
    for depth, p in enumerate(degrees):
        size = prod(degrees[depth+1:])
        expected.add((1 << (size*p))-1)
        for start in range(0, n, size*p):
            for j in range(p-1):
                a = start+j*size
                g = list(range(n))
                g[a:a+2*size] = g[a+size:a+2*size]+g[a:a+size]
                gens.append(g)
    found = set()
    for mask in range(1, 1 << n, 2):
        orbit = {mask}
        queue = [mask]
        good = True
        while queue and good:
            x = queue.pop()
            for g in gens:
                y = sum(1 << t for i, t in enumerate(g) if (x >> i) & 1)
                if y != mask and y & mask:
                    good = False
                    break
                if y not in orbit:
                    orbit.add(y)
                    queue.append(y)
        if good:
            found.add(mask)
    require(expected == found, degrees, found)
    print("tree", degrees, "block sizes", sorted(m.bit_count() for m in found))


if __name__ == "__main__":
    for p in (2, 3, 5, 7, 11):
        transvections(p)
    conjugation()
    branches()
    for levels in [(2, 2), (2, 3), (3, 2), (2, 2, 2), (3, 3),
                   (2, 5), (5, 2), (2, 2, 3), (2, 3, 2), (3, 2, 2)]:
        wreath(levels)
