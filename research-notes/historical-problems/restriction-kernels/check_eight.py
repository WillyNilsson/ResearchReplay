"""Small independent computations for eight.tex.

Run with python3 -I check_eight.py.  These checks concern finite
identities.  They do not prove the realization or prime-counting results.
"""

from itertools import product
from math import isqrt, pi
from cmath import exp
from random import Random


def require(result):
    if not result:
        raise AssertionError("finite check failed")


def mul(a, b):
    return tuple(sum(a[2 * i + t] * b[2 * t + j] for t in (0, 1))
                 for i in (0, 1) for j in (0, 1))


def action(a, v):
    return (a[0] * v[0] + a[1] * v[1], a[2] * v[0] + a[3] * v[1])


def sub(a, b):
    return tuple(x - y for x, y in zip(a, b))


def plus(a, b):
    return tuple(x + y for x, y in zip(a, b))


def scale(a, k):
    return tuple(k * x for x in a)


def mod(a, k):
    return tuple(x % k for x in a)


def divide(a, k):
    require(all(x % k == 0 for x in a))
    return tuple(x // k for x in a)


def bracket(a, b):
    return sub(mul(a, b), mul(b, a))


def pair(v, w):
    return (v[0] * w[1] - v[1] * w[0]) % 2



IDENTITY = (1, 0, 0, 1)
ZERO = (0, 0, 0, 0)
TRAN = (1, 1, 0, 1)
CUBE = (0, -1, 1, -1)
PLANES = tuple(product(range(2), repeat=4))
VECTORS = tuple(product(range(2), repeat=2))


def trace(a):
    return a[0] + a[-1]


def defect(rho, lift):
    return mod(divide(bracket(rho, lift), 4), 2)


def commutes(a, b, level):
    return mod(bracket(a, b), level) == ZERO


def check_lift(lift):
    # All lifts of the split residual Frobenius, with the specified
    # commuting matrix H on E[4].  Vary a change of local representative
    # by all four-torsion coboundaries in geometric coordinates.
    count = obstructions = readings = 0
    for b in product(range(4), repeat=4):
        rho = plus(IDENTITY, scale(b, 2))
        if not commutes(rho, lift, 4):
            continue
        count += 1
        d = defect(rho, lift)
        if d != ZERO:
            obstructions += 1
            require(trace(d) % 2 == trace(mul(d, lift)) % 2 == 0)
            if lift == CUBE:
                require(not commutes(d, CUBE, 2))
                require((d[0] * d[3] - d[1] * d[2]) % 2 == 1)
            if lift == TRAN:
                require(any(pair(action(d, u), v) == 1
                            for u in VECTORS for v in VECTORS
                            if mod(action(TRAN, v), 2) != v))
        for u in VECTORS:
            z = u  # an eighth-torsion coordinate with 4Z=U
            for sign in (1, -1):
                f = sub(scale(rho, sign), IDENTITY)
                expected = mod(action(d, u), 2)
                diff = sub(action(f, action(lift, z)), action(lift, action(f, z)))
                for shift in product(range(4), repeat=2):
                    inertia = mod(divide(scale(shift, -4), 4), 2)
                    frob = mod(divide(plus(diff, scale(action(f, shift), 2)), 4), 2)
                    local = action(plus(b, scale(IDENTITY, int(sign == -1))), inertia)
                    require(mod(sub(frob, local), 2) == expected)
                    readings += 1
    require((count, obstructions, readings) == (64, 48, 8192))
    return count, obstructions, readings


def check_scalar_test():
    # For every nonscalar h and every nonscalar A commuting with it,
    # construct the indicated polynomial lift using each lift of A.
    # Check commutation through 4 and equality of all candidate defects
    # at every scalar-mod-four Frobenius.
    checks = first = 0
    for h in PLANES:
        if h in (IDENTITY, ZERO):
            continue
        space = [a for a in PLANES if commutes(h, a, 2)]
        require(len(space) == 4)
        for a in space:
            if a in (IDENTITY, ZERO):
                continue
            require(mod(sub(h, a), 2) in (IDENTITY, ZERO))
            for b in PLANES:
                a4 = plus(a, scale(b, 2))
                lift = plus(a4, mod(sub(h, a), 2))
                rho = plus(IDENTITY, scale(a4, 2))
                require(mod(lift, 2) == h and commutes(rho, lift, 8))
                for other in space:
                    require(commutes(plus(IDENTITY, scale(other, 2)), lift, 4))
                first += 1
        for sign, b in product((1, 3), PLANES):
            rho = plus(scale(IDENTITY, sign), scale(b, 4))
            require(len({defect(rho, plus(h, scale(j, 2)))
                         for j in PLANES}) == 1)
            checks += 1
    require(checks == first == 448)
    return first, checks


def check_residual_vectors():
    nonzero = [v for v in VECTORS if any(v)]
    require({v for v in nonzero if mod(action(TRAN, v), 2) == v} == {(1, 0)})
    for v in nonzero:
        require(pair(v, action(CUBE, v)) == 1)
    # The binary orientation toggle at the third rational direction.
    require([v[0] * pair((1, 0), v) for v in nonzero] == [0, 0, 1])
    # Three nonzero vectors determine an affine reading, and 0,V1,V2
    # allow the three independent changes at the denominator and marks.
    affine = {tuple((sum(a*b for a, b in zip(row, v)) + shift) % 2
                    for v in VECTORS) for row in VECTORS for shift in (0, 1)}
    require(len(affine) == 8)
    require(len({v[1:] for v in affine}) == len({v[:3] for v in affine}) == 8)
    # The transvection identities use coordinates y, linear, quadratic.
    shifts = {(u, u, u ^ w) for u, w in VECTORS}
    require(len({(v[0], v[2]) for v in shifts}) == 4)
    require(len({(v[1], v[2]) for v in shifts}) == 4)
    # The order-three shift acts transitively on nonzero vectors.
    require(len({mod(action(h, (1, 0)), 2)
                 for h in (ZERO, IDENTITY, CUBE, mul(CUBE, CUBE))}) == 4)
    return len(affine), len(shifts)


def compose(a, b, order):
    # The dihedral group of order eight times a cyclic group.
    return ((a[0] + (-1) ** a[1] * b[0]) % 4, (a[1] + b[1]) % 2,
            (a[2] + b[2]) % order)


def inverse(a, order):
    return ((-((-1) ** a[1]) * a[0]) % 4, a[1], (-a[2]) % order)


def residual_value(v, i, order):
    for _ in range(i):
        v = (0, 1, 3, 2)[v] if order == 2 else (0, 2, 3, 1)[v]
    return v


def check_probe(order):
    elements = list(product(range(4), range(2), range(order)))
    base = [x for x in elements if x[2] == 0]
    identity = (0, 0, 0)
    require(all(compose(x, inverse(x, order), order) == identity for x in elements))
    rng = Random(20270101 + order)
    count = 0
    for _ in range(60):
        bits = {identity: 0}
        for g in elements:
            if g not in bits:
                bits[inverse(g, order)] = bits[g] = rng.randrange(2)
        cols = [{g: rng.randrange(4) for g in base} for _ in range(5)]
        for branch in base:
            answers = []
            for j in range(len(cols)):
                ramified_bit = rng.randrange(2)
                value = ramified_bit * cols[j][branch]
                for i, col in enumerate(cols):
                    for g in elements:
                        relative = compose(inverse(branch, order), g, order)
                        coefficient = bits[relative]
                        if i == j and relative == identity:
                            coefficient = ramified_bit
                        v = residual_value(col[(g[0], g[1], 0)], g[2], order)
                        value ^= coefficient * v
                answers.append(value)
            require(len(set(answers)) == 1)
            count += 1
    return count


def is_prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def cubic(x, y):
    return x ** 3 - 3 * x * y ** 2 + y ** 3


def quadratic(x, y):
    return x * x + y * y


def check_spacing(form, degree):
    # Cyclic cubic X^3-3X+1 or quadratic X^2+1. Use actual marked
    # primes and rational integers for the short-vector coordinates.
    x = 81
    hits = 0
    for p in range(127, 503):
        if not is_prime(p):
            continue
        roots = [r for r in range(p) if form(r, 1) % p == 0]
        if not roots:
            continue
        require(len(roots) == degree)
        for h in range(1, p):
            d = 5
            z = (h * d + p // 2) % p - p // 2
            if abs(z) * x > p:
                continue
            root = roots[0]
            m_freq = (h * root) % p
            center = (x * m_freq + p // 2) // p
            a, b = min(((round(b * center / x), b) for b in range(1, 10)),
                       key=lambda ab: abs(ab[1] * center - ab[0] * x))
            require(abs(b * center - a * x) <= 9)
            shift = d * (b * m_freq - p * a)
            require(abs(shift) <= 2 * d * p / 9)
            require((shift - root * b * z) % p == 0)
            require(form(shift, b * z) != 0 and form(shift, b * z) % p == 0)
            hits += 1
    require(hits > 0)
    return hits


def check_fourier(form):
    # Compare one incidence count to its exact Fourier expansion for
    # sparse denominators and one residue class on the numerator.
    denominators = [m for m in range(11, 142) if is_prime(m) and m % 4 == 1]
    numerators = list(range(5, 180, 7))
    total = 0
    for p in range(181, 400):
        if not is_prime(p):
            continue
        roots = [r for r in range(p) if form(r, 1) % p == 0]
        if not roots:
            continue
        r = roots[0]
        direct = sum((n - r * m) % p == 0 for n in numerators for m in denominators)
        additive = [exp(2j * pi * t / p) for t in range(p)]
        score = sum(sum(additive[(h * n) % p] for n in numerators)
                    * sum(additive[(-h * r * m) % p] for m in denominators)
                    for h in range(p)) / p
        require(abs(score - direct) < 1e-8)
        total += direct
    require(total > 0)
    return total


def check_linear_sieve():
    # On a line n-am=t, check the exact half of nonzero m/q mod q
    # that give the prescribed sign, with a second root condition.
    count = 0
    for q in (3, 5, 7, 11, 13):
        for a in range(3):
            for other in set(range(3)) - {a}:
                for t in range(1, 19):
                    if t % q == 0:
                        continue
                    allowed = [m for m in range(17*q*q) if m % q == 0
                               and m % (q*q) and (t + (a-other)*m) % 17 == 0]
                    require(len(allowed) == q-1)
                    for unit in (1, 2, 3, 4):
                        if unit % q == 0:
                            continue
                        signs = [pow((m//q) * (t + a*m)**3 * unit, (q-1)//2, q)
                                 for m in allowed]
                        require(signs.count(1) == signs.count(q-1) == (q-1)//2)
                        count += 1
    return count


if __name__ == "__main__":
    print("C3 commuting reductions, nonzero defects, local changes:", check_lift(CUBE))
    print("C2 commuting reductions, nonzero defects, local changes:", check_lift(TRAN))
    print("rational polynomial lifts and scalar witnesses:", check_scalar_test())
    print("affine and transvection shifts:", check_residual_vectors())
    print("D8 x R probes, for R trivial, order two and order three:",
          [check_probe(order) for order in (1, 2, 3)])
    for form, degree in ((quadratic, 2), (cubic, 3)):
        print(form.__name__, "short coordinates and Fourier incidences:",
              check_spacing(form, degree), check_fourier(form))
    print("probe congruences on a rational root line:", check_linear_sieve())

