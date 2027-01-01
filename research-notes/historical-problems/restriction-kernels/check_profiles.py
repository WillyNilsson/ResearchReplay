"""Finite checks for profiles.tex. Python 3, standard library only.

Vectors over F2 are packed with the first coordinate in the low bit.
The tests deliberately count preimages of local conditions, including
the ones that map to zero. No global Selmer group is computed.
"""
from functools import lru_cache
from itertools import product
from math import gcd


@lru_cache(None)
def subspaces(n):
    z = frozenset({0})
    seen, work = {z}, [z]
    while work:
        u = work.pop()
        for x in range(1, 1 << n):
            if x not in u:
                v = u | {x ^ y for y in u}
                if v not in seen:
                    seen.add(v)
                    work.append(v)
    return tuple(sorted(seen, key=lambda a: (len(a), sorted(a))))


def lg(n):
    assert n > 0 and n & (n-1) == 0
    return n.bit_length()-1


def pair(x):
    return x & 1, (x >> 1) & 1


def vector(x, y):
    return (x & 1) | ((y & 1) << 1)


def apply(g, x, y):
    a, b, c, d = g
    return a*x+b*y, c*x+d*y


def residual(g, x):
    return vector(*apply(g, *pair(x)))


def invdims(g, C):
    # Lattice of the quotient by C, modulo twice that lattice,
    # as a subquotient of (Z/4)^2. No graph identity used here.
    twice = {tuple(2*i for i in pair(c)) for c in C}
    count = 0
    for x, y in product(range(4), repeat=2):
        if vector(x, y) in C:
            u, v = apply(g, x, y)
            count += ((u-x) % 4, (v-y) % 4) in twice
    assert count % len(C) == 0
    return lg(count//len(C))


def stable(M, g):
    return all(g[x] in M for x in M)


def local():
    # The first block corresponds to a distinguished degree-one place.
    # The second represents an unramified coordinate. U need not be
    # a sum of two local submodules.
    mats = [g for g in product(range(4), repeat=4)
            if (g[0]*g[3]-g[1]*g[2]) % 2]
    count, smaller, zero_kernel = 0, 0, 0
    second = sorted({tuple(residual(g, x) for x in range(4)) for g in mats})
    for g in mats:
        f = tuple(residual(g, x) for x in range(4))
        im = {x ^ f[x] for x in range(4)}
        e = invdims(g, frozenset({0}))
        for sign in (-1, 1):
            delta = {}
            for x in range(4):
                if f[x] == x:
                    i, j = pair(x)
                    y, z = apply(g, i, j)
                    delta[x] = vector((sign*y-i)//2, (sign*z-j)//2)
            for C in subspaces(2):
                if not stable(C, f):
                    continue
                count_tame = sum(x in delta and (delta[x] ^ u) in im
                                 for x in C for u in C)
                # Divide by |C|, since the local unramified coordinate
                # is taken before passage to coinvariants.
                assert lg(count_tame)-lg(len(C)) == invdims(g, C)-e
            for other in second:
                fg = tuple(f[x & 3] + 4*other[x >> 2] for x in range(16))
                ambient = {x ^ fg[x] for x in range(16)}
                for U in subspaces(4):
                    if not stable(U, fg):
                        continue
                    C = U & {0, 1, 2, 3}
                    ok = sum(x in delta and (delta[x] ^ (u & 3)) in im
                             for x in C for u in U)
                    ratio = lg(ok)-lg(len(U))
                    target = invdims(g, C)-e
                    assert ratio <= target
                    smaller += ratio < target
                    # Inverse image of ZERO on the full module.
                    pre = U & ambient
                    own = {x ^ fg[x] for x in U}
                    assert own <= pre
                    zero_kernel += len(pre) > len(own)
                    assert lg(len(pre))-lg(len(U)) <= target
                    count += 1
    assert smaller and zero_kernel
    print("Local module tests", count, "strict inequalities", smaller,
          "nontrivial preimages of zero", zero_kernel)


def binary_rank(columns):
    pivots = {}
    for value in columns:
        while value:
            i = value.bit_length()
            if i in pivots:
                value ^= pivots[i]
            else:
                pivots[i] = value
                break
    return len(pivots)


def fixed_permutation(n, exponent):
    # On a cyclotomic factor of conductor 2n this matrix is the
    # reduction of the signed cyclic shift (the sign disappears).
    return n-binary_rank((1 << ((i+exponent) % n)) ^ (1 << i) for i in range(n))


def lattice():
    count = 0
    for d in range(1, 9):
        n = 2**d
        for r in range(d+1):
            parts = [2**(d-r)] + [2**(i-1) for i in range(d-r+1, d+1)]
            assert sum(parts) == n
            for t in range(n):
                j = lg(n//gcd(t, n))
                dim = 2*sum(fixed_permutation(a, t) for a in parts)
                assert dim == 2*gcd(t, n)*(1+min(r, j))
                count += 1
        for j in range(d+1):
            c = 2**(d-j)
            profile = [0] + [2*c*(1+min(r, j)) for r in range(d+2)]
            multiplicities = [2*profile[i]-profile[i-1]-profile[i+1]
                              for i in range(1, d+2)]
            assert multiplicities == [2*c*int(i == j) for i in range(d+1)]
    print("Cyclic lattice tests", count)


def tests():
    # Test all distinct exponent multisets through height six,
    # with 0-3 copies at each height and a mock divisible part.
    count = 0
    for sizes in product(range(4), repeat=6):
        for div in range(3):
            h = [div*i+sum(min(j, i)*n for j, n in enumerate(sizes, 1))
                 for i in range(8)]
            assert [2*h[i]-h[i-1]-h[i+1] for i in range(1, 7)] == list(sizes)
            assert h[7]-h[6] == div
            count += 1
    print("Finite profiles with divisible terms", count)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertion checks")
    local()
    lattice()
    tests()
