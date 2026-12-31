#!/usr/bin/env python3
"""Independent finite checks for Prescribing two-primary groups.

Python 3.10+ standard library. Run without -O so assertions are active.
No global arithmetic, analytic estimates or asymptotic claims are tested.
"""
from collections import Counter
from itertools import combinations, product


if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def dot(x, y):
    return (x & y).bit_count() & 1


def add_vector(piv, value):
    while value:
        k = value.bit_length()
        if k not in piv:
            piv[k] = value
            break
        value ^= piv[k]
    return value


def rank(vectors):
    piv = {}
    for value in vectors:
        add_vector(piv, value)
    return len(piv)


def matrix_test():
    """Lemma 13. Give the 9*36 free bits of T independent variables.

    T(E_i,E_i)=E_i. Test every ordered rank-one pair on all allowed
    left and right kernels. A reduced row with constant bit alone
    contradicts the hypothesis that all these evaluations vanish.
    """
    def outer(a, b):
        return sum(b << (3*i) for i in range(3) if a >> i & 1)

    n = 9
    pairs = list(combinations(range(n), 2))
    piv = {}
    total = 0
    for x, y in product(range(1,8), repeat=2):
        pts = [outer(a,b) for a,b in product(range(1,8), repeat=2)
               if dot(a,x) == dot(b,y) == 0]
        assert len(pts) == 9
        tests = outer(x,y)
        for A, B in combinations(pts,2):
            h = sum(1 << t for t,(i,j) in enumerate(pairs)
                    if ((A >> i & B >> j) ^ (B >> i & A >> j)) & 1)
            row = dot(A & B, tests)
            for k in range(n):
                if tests >> k & 1:
                    row |= h << (1 + k*len(pairs))
            add_vector(piv, row)
            total += 1
    assert piv.get(1) == 1
    print(f"Matrix obstruction: {total} equations in {n*len(pairs)} free bits, "
          f"augmented rank {len(piv)}. Contradiction recovered.")


def q(x):
    return dot(x & 0x555555, x >> 1)


def polar(x, y):
    return q(x ^ y) ^ q(x) ^ q(y)


def reflection(x, v):
    assert q(v)
    return x ^ (polar(x,v)*v)


def unit(x,a,b):
    return x ^ (polar(x,a)*b) ^ (polar(x,b)*a)


def lagrangians(n):
    v = [x for x in range(1,1 << (2*n)) if not q(x)]
    fam = {frozenset([0])}
    for _ in range(n):
        fam = {L | frozenset(x ^ y for y in L) for L in fam for x in v
               if x not in L and all(not polar(x,y) for y in L)}
    return fam


def check_orthogonal():
    n = 3
    spaces = lagrangians(n)
    assert len(spaces) == 30
    e = [1 << (2*i) for i in range(n)]
    f = [2*x for x in e]
    V = range(1 << (2*n))
    r = [x for x in V if q(x)]
    table = []
    for i,j in combinations(range(n),2):
        k = 3-i-j
        w = e[k] ^ f[k]
        for a,b in product((e[i],f[i]),(e[j],f[j])):
            op = []
            for x in V:
                y = z = x
                for v in [w,w^a,w^b,w^a^b]:
                    y = reflection(y,v)
                for _ in range(2):
                    z = unit(unit(z,a,e[k]),f[k],b)
                assert y == z == unit(x,a,b)
                op.append(y)
            table.append(op)
    def distance(L,M):
        return n - ((len(L & M)).bit_length()-1)
    for L in spaces:
        assert sum(distance(L,M) == 1 for M in spaces) == 7
        seen = {L}
        while True:
            new = seen | {frozenset(op[x] for x in M) for op in table for M in seen}
            if new == seen:
                break
            seen = new
        assert seen == {M for M in spaces if distance(L,M) % 2 == 0}
        assert len(seen) == 15
        for v in r:
            images = [[],[]]
            for x,s in product(L, (0,1)):
                y = x ^ (s*v)
                a, b = polar(x,v)^s, s
                assert q(y) == a*b
                if b == 0:
                    images[0].append(y)
                if a == 0:
                    images[1].append(y)
            assert Counter(images[0]) == Counter(L)
            assert Counter(images[1]) == Counter(reflection(x,v) for x in L)
    print("Hyperbolic 6-space: 30 Lagrangians, two orbits of size 15, "
          f"{len(spaces)*len(r)} controlled reflections.")


def binary_quartic_test():
    """Use coefficients of four times the quartic to stay integral."""
    total = 0
    for x,y,A in product(range(-6,7), repeat=3):
        B = y*y - x**3 - A*x
        if 4*A**3+27*B**2 == 0:
            continue
        a,b,c,d,e = 1,0,-6*x,8*y,-(3*x*x+4*A)
        I = 12*a*e - 3*b*d + c*c
        J = 72*a*c*e + 9*b*c*d - 27*a*d*d - 27*b*b*e - 2*c**3
        assert (I,J) == (-3*16*A, -27*64*B)
        total += 1
    print(f"Projection quartics: {total} nonsingular triples.")


def check_profiles():
    count = 0
    for s in range(1,5):
        d = 2**s
        # The map n -> b and the proposed inverse should compose to I.
        for a,b in product(range(1,d), repeat=2):
            assert -sum((-1)**dot(a,x)*dot(b,x) for x in range(d)) == (d//2)*(a==b)
    for n in range(0,11):
        for S in range(1 << n):
            if S.bit_count() & 1:
                continue
            assert rank(S ^ (1 << i) for i in range(n) if S >> i & 1) == S.bit_count()
            count += 1
    # The three prescribed counts 2m_i occur exactly for triangles.
    for a,b,c in product(range(10),repeat=3):
        z = (a-b+c,b-a+c,a+b-c)
        assert tuple(sum(z[l-1]*dot(l,x) for l in range(1,4))
                     for x in range(1,4)) == (2*a,2*b,2*c)
        assert (min(z) >= 0) == (2*max(a,b,c) <= a+b+c)
    print(f"Profiles: inverses through degree 16, {count} even submatrices, "
          "1000 triangle tests.")


if __name__ == "__main__":
    matrix_test()
    check_orthogonal()
    binary_quartic_test()
    check_profiles()
