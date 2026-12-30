"""Finite checks for defects.tex. Python 3.10+ and SymPy.

These check equations and small combinatorial models, not the geometry,
the comparison theorems, the specialization, or the universal claims.
"""
from itertools import product, combinations
from math import gcd, lcm

from sympy import Matrix, diag, symbols, expand


def equations():
    t, u, a, z = symbols("t u a z")
    cubic = (t-z)**3+z**3-3*z-u
    w = 6*t*z-3*(t*t+1)
    quartic = -3*t**4+18*t*t+12*u*t+9
    assert expand(w*w-quartic-12*t*cubic) == 0
    shift = a*t*t-3-2*u*t
    quad = (a*a+3)*t*t-4*u*a*t+4*u*u-6*a-18
    assert expand(shift**2-quartic-t*t*quad) == 0
    x, y = 6*(a+1), 6*((a*a+3)*t-2*u*a)
    assert expand(y*y-x**3+432*(u*u-4)-36*(a*a+3)*quad) == 0

    # y^2+y=x^3+4x-25
    b2, b4, b6 = 0, 8, 1-4*25
    c4, c6 = -24*b4, -216*b6
    delta = -8*b4**3-27*b6**2
    assert (delta, c4, -c6) == (-7*13*2953, -192, -21384)
    assert gcd(c4, delta) == 1
    for p in (7, 13):
        assert delta % p == 0 and delta % (p*p) != 0 and -c6 % p == 1
    for p, count in [(2, 3), (5, 8)]:
        points = sum((y*y+y-x**3-4*x+25) % p == 0
                     for x, y in product(range(p), repeat=2))
        assert points+1 == count
    assert all((4*x**3+16*x-99) % 23 for x in range(23))


def pencil():
    # Coordinates H, E11,E12,E13, E21,...,E33 (total transforms).
    h, *e = diag(*([1]*10)).columnspace()
    gram = diag(1, *([-1]*9))
    fiber = 3*h-sum(e, 0*h)
    v = [h-e[0]-e[3]-e[6]]
    for j in (0, 3, 6):
        v.extend((e[j]-e[j+1], e[j+1]-e[j+2]))
    sec = e[2::3]
    assert abs(Matrix.hstack(*v, *sec).det()) == 1
    d = Matrix.hstack(*(h-sum(e[j:j+3], 0*h) for j in (0, 3, 6)))
    assert d.T*gram*Matrix.hstack(*v) == Matrix.zeros(3, 7)
    assert d.T*gram*Matrix.hstack(*sec) == Matrix.eye(3)
    assert (d.T*gram*d)[1:, 1:] == Matrix([[-2, 1], [1, -2]])
    assert fiber == 3*v[0]+2*sum(v[1::2], 0*h)+sum(v[2::2], 0*h)
    assert all((c.T*gram*c)[0] == -2 for c in v)


def character_check(bound):
    count = 0
    orbits = 0
    for n in range(1, bound+1):
        if n % 6 not in (0, 1):
            continue
        r = n % 6
        assert (4*n+2*r) % 6 == 0
        labels = set()
        for i in range(1, n):
            for j in (-1, 1):
                residues = [(6*i+j*n) % (6*n), (-2*j*n) % (6*n),
                            (-6*i+j*n) % (6*n)]
                h = sum(x != 0 for x in residues)-1-sum(residues)//(6*n)
                assert sum(residues) % (6*n) == 0
                if 6*i in (n, 5*n):
                    assert 0 in residues and h == 0
                    continue
                assert all(residues)
                assert h == int((n < 6*i < 5*n) == (j == -1))
                labels.add(i)
                count += 1
        assert 2*len(labels) == (8*n+4*r-2)-(6*n+4)
        units = [v for v in range(1, lcm(n, 6), 6) if gcd(v, n) == 1]
        for i in labels:
            assert any(n < 6*(v*i % n) < 5*n for v in units)
        for p in (7, 13):
            m = n
            while m % p == 0:
                m //= p
            assert m % 6 == n % 6
            if m != n:
                continue
            remaining = set(labels)
            while remaining:
                i = min(remaining)
                j, orbit = i, []
                while j in remaining:
                    remaining.remove(j)
                    orbit.append(j)
                    j = (p*j) % n
                assert j == i
                assert any(any(n < 6*(v*k % n) < 5*n for k in orbit)
                           for v in units)
                orbits += 1
    return count, orbits



def rank_f2(rows):
    pivots = {}
    for x in rows:
        while x:
            k = x.bit_length()
            if k not in pivots:
                pivots[k] = x
                break
            x ^= pivots[k]
    return len(pivots)


def mask(*args):
    return sum(1 << i for i in args)


def signs():
    # Four blocks of eight. Each half-block has labels 0,1,2,3.
    blocks = [255 << (8*j) for j in range(4)]
    same_parity = [blocks[0] ^ blocks[i] for i in (1, 2, 3)]
    for even in (False, True):
        # C = center and terminals. P = p0 plus section points.
        layout = ["CC", "CC", "PP", "PP"] if even else ["CP"]*4
        generators = []
        extra = [0, 0, 0]
        for j, shape in enumerate(layout):
            b = 8*j
            for k, kind in enumerate(shape):
                t = b+4*k
                if kind == "C":
                    generators.extend(mask(t, t+i) for i in (1, 2, 3))
                else:
                    generators.append(15 << t)
                    for i in (1, 2, 3):
                        extra[i-1] ^= mask(t, t+i)
            generators.extend(mask(b+i, b+4+i) for i in (1, 2, 3))
        # One horizontal section for each label. The choices of lifts
        # can be changed independently modulo the vertical generators.
        for i in (1, 2, 3):
            generators.append(mask(*(8*j+i for j in range(4))))
        constraints = same_parity+(extra if even else [])
        assert rank_f2(same_parity+extra[1:]) == 5
        for row in generators:
            assert all((row & t).bit_count() % 2 == 0 for t in constraints)
        assert rank_f2(generators) == 32-rank_f2(constraints)
        assert rank_f2(generators) == (27 if even else 29)


def products():
    tests = 0
    for m in range(1, 8):
        orders = (6, 7, 12, 13, 19, 24, 42)[:m]
        observed = [1]*(3*m+1)
        for degrees in product(range(4), repeat=m):
            cost = 1
            for n, d in zip(orders, degrees):
                if d == 2:
                    cost *= n
            c = sum(degrees)
            observed[c] = lcm(observed[c], cost)
            tests += 1
        for c, obs in enumerate(observed):
            t = min(c//2, 3*m-c)
            target = 1
            for tup in combinations(orders, t):
                term = 1
                for n in tup:
                    term *= n
                target = lcm(target, term)
            assert obs == target
        if m > 1:
            # Number of tensor words of the two largest orders.
            exps = [max(sum(w), m-sum(w)) for w in product((0, 1), repeat=m)]
            assert exps.count(m) == 2
            assert exps.count(m-1)+2*41*m == (166 if m == 2 else 84*m)
    return tests


if __name__ == "__main__":
    equations()
    pencil()
    print("Cubic, Weierstrass, reduction and divisor calculations passed.")
    count, orbits = character_check(600)
    print(f"{count:,} character lines and {orbits:,} Frobenius orbits checked.")
    signs()
    print("Both sign models passed with ranks 29 and 27.")
    print(f"{products():,} mixed degree choices checked.")
