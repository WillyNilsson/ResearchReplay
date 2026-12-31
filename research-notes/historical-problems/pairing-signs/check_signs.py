#!/usr/bin/env python3
"""Exact finite checks for the four-covering and Cassels--Tate draft."""
from fractions import Fraction
from itertools import combinations, product
from math import gcd


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def det(rows):
    if len(rows) == 1:
        return rows[0][0]
    return sum((-1)**i*x*det([r[:i]+r[i+1:] for r in rows[1:]])
               for i, x in enumerate(rows[0]) if x)


def cusp():
    # Order of variables r, t, a, b, c. Last four tests are 2w.
    forms = [tuple(int(i == j) for j in range(5)) for i in range(5)]
    forms += [(2, -2, -1, 0, 1), (2, -2, 1, 0, -1),
              (2, 2, -1, 0, -1), (2, 2, 1, -2, -1)]
    rays = set()
    for block in combinations(forms, 4):
        v = tuple((-1)**j*det([row[:j] + row[j+1:] for row in block])
                  for j in range(5))
        k = gcd(*v)
        if not k:
            continue
        if sum(v) < 0:
            k = -k
        ray = tuple(x//k for x in v)
        if all(dot(f, ray) >= 0 for f in forms):
            rays.add(ray)
    assert rays
    bounds = []
    for r, t, a, b, c in sorted(rays):
        z4 = [-3*a-2*b-c, a-2*b-c, a+2*b-c, a+2*b+3*c]
        assert sum(z4) == 0
        w4 = [4*(r+s*t) + z4[i] + z4[j] for s in (-1, 1)
              for i in range(4) for j in range(i, 4)]
        deficit4 = sum(max(0, -u) for u in w4)
        h = 2*t+3*a+4*b+3*c
        gap4 = 4*h-deficit4
        if t+a+b+c:
            assert gap4 > 0
            bounds.append(Fraction(gap4, 4*(t+a+b+c)))
        else:
            assert deficit4 == 0
    # The deficit is convex and homogeneous, so testing rays suffices.
    print("Cusp extreme rays", len(rays), "minimum saving coefficient", min(bounds))


def resolvent():
    for u, v, a, b in product(range(-3, 4), repeat=4):
        # Twice the symmetric matrix of the pencil, in order x,y,z,t.
        mat = [[2*u, 0, -a*v, -v], [0, 2*v, 0, 0],
               [-a*v, 0, -2*b*v, -u], [-v, 0, -u, 0]]
        assert det(mat) == 4*(-u**3*v-a*u*v**3+b*v**4)
    print("Resolvent evaluations", 7**4)


def bit(x, y):
    return (x & y).bit_count() & 1


def sign(x, y):
    return (-1)**bit(x, y)


def affine():
    tests = 0
    for chars in [(0,), (0, 1), (0, 1, 1), (0, 1, 2, 3), (0, 3, 5, 6, 7),
                  tuple(range(8)), (0, 1, 2, 4, 8)]:
        n = max(chars).bit_length()
        directions = {sum((c ^ bit(ell, x)) << i for i, x in enumerate(chars))
                      for ell in range(1 << n) for c in (0, 1)}
        for mask in range(1 << len(chars)):
            xor = 0
            for i, x in enumerate(chars):
                if mask >> i & 1:
                    xor ^= x
            deterministic = not (xor or mask.bit_count() & 1)
            assert sum(sign(b, mask) for b in directions) == len(directions)*deterministic
            tests += 1
    print("Affine character tests", tests)


def transforms():
    # Simulate the transform, including the two dependent choices y=0,x,
    # for alternating forms and arbitrary dimensions of the strict kernel.
    count = 0
    for n in range(1, 6):
        w = range(1 << n)
        slots = list(combinations(range(n), 2))
        for bits in range(1 << len(slots)):
            rows = [0]*n
            for j, (a, b) in enumerate(slots):
                if bits >> j & 1:
                    rows[a] |= 1 << b
                    rows[b] |= 1 << a
            bvec = [sum(bit(x, row) << k for k, row in enumerate(rows)) for x in w]
            assert all(bit(bvec[x], x) == 0 for x in w)
            for m in range(0, n+1):
                mask = (1 << m) - 1
                for x in range(1, 1 << n):
                    target = x & mask
                    signed = [0]*(1 << m)
                    for y in w:
                        if y and y != x:
                            signed[y & mask] += sign(bvec[x], y)
                    # Invert the transform by orthogonality at every u.
                    for u, total in enumerate(signed):
                        full = (1 << n)*sign(bvec[x], u) if bvec[x] <= mask else 0
                        assert (total+int(u == 0)+int(u == target))*(1 << m) == full
                    count += 1
    print("Pair and dependent-term transforms", count)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions are active")
    cusp()
    resolvent()
    affine()
    transforms()
