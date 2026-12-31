"""Finite implementation checks for the tensor and rank arguments.
Run directly under Python 3.10+ without -O. No third-party dependencies.
"""
from collections import Counter
from itertools import product


def elliptic():
    # The alternating tensor of a,b,c survives both Lie generators
    # sending the weight-two vector c into the lower-weight plane a,b.
    from itertools import permutations
    det = {p: (-1)**sum(x > y for i, x in enumerate(p) for y in p[i+1:])
           for p in permutations(range(3))}
    for image in range(2):
        terms = Counter()
        for p, sign in det.items():
            terms[tuple(image if x == 2 else x for x in p)] += sign
        assert not any(terms.values())
    print("Both shears kill the alternating tensor.")


def torus():
    # Multiplicity blocks for positive, negative and zero weights.
    # Enumerate Lie brackets as actual signed partial permutation actions.
    total = 0
    for rank in range(1, 5):
        for dims in product(range(1, 4), repeat=rank):
            a = [i**2 + 1 for i in range(1, rank+1)]
            for residual in (0, 1, 3):
                grades = [w for w, d in zip(a, dims) for _ in range(d)]
                grades += [0]*residual
                g = len(grades)
                grades += [-x for x in grades]
                def J(k):
                    return (-1, k-g) if k >= g else (1, k+g)
                def Jpart(k, degree):
                    s, l = J(k)
                    return (s if grades[l]-grades[k] == degree else 0), l
                def comp(k, r, s):
                    t, l = Jpart(k, s)
                    u, m = Jpart(l, r)
                    assert k == m
                    return t*u
                for d in a:
                    for k, w in enumerate(grades):
                        result = comp(k, -2*d, 2*d) - comp(k, 2*d, -2*d)
                        assert result == (w == d) - (w == -d)
                attainable = set()
                for subset in product((-1, 0, 1), repeat=rank):
                    weights = [x for x, m in zip(subset, dims) for _ in range(m)]
                    weights += [0]*residual
                    weights += [-x for x in weights]
                    size = weights.count(-1)
                    assert size == sum(abs(x)*m for x, m in zip(subset, dims))
                    assert size + sum(m for x, m in zip(subset, dims) if not x) == g-residual
                    attainable.add(size)
                    total += 1
                assert max(attainable) == g-residual
    print(f"Signed projections and remaining ranks checked on {total:,} choices.")


def clifford():
    # Orthogonal basis with the first two squares +1 and the rest -1.
    # Take e=(b0+b2)/2, f=(b0-b2)/2, so ef+fe=1.
    from fractions import Fraction
    def times(a, b):
        neg = ((a & b) >> 2).bit_count()
        while a:
            lo = a & -a
            neg += (b & (lo-1)).bit_count()
            a -= lo
        return (-1)**neg
    def reverse(a):
        l = a.bit_count()
        return (-1)**(l*(l-1)//2)
    def mul(x, y):
        out = Counter()
        for a, s in x.items():
            for b, t in y.items():
                out[a ^ b] += s*t*times(a, b)
        return {k: v for k, v in out.items() if v}
    def add(x, y):
        z = Counter(x)
        z.update(y)
        return {k: v for k, v in z.items() if v}
    def scale(x, t):
        return {k: v*t for k, v in x.items()}
    for n in range(3, 13):
        for x in range(1 << n):
            # tau(x* (Jx) a), using a=-J on even and a=J on odd.
            v = times(3, x)*times(x, 3 ^ x)*times(3, 3)*reverse(x)
            assert v * (-1)**(1+x.bit_count()) == 1
        e, f = ({1: Fraction(1, 2), 4: Fraction(s, 2)} for s in (1, -1))
        p, q = mul(e, f), mul(f, e)
        assert mul(e, e) == mul(f, f) == {}
        assert add(p, q) == {0: 1}
        assert mul(p, p) == p and mul(q, q) == q and not mul(p, q)
        assert {k: v*reverse(k) for k, v in p.items()} == q
        for t in (Fraction(3), Fraction(-5, 2), Fraction(7, 11)):
            g = add(scale(p, t), scale(q, 1/t))
            inv = add(scale(p, 1/t), scale(q, t))
            def conjugate(x):
                return mul(g, mul(x, inv))
            assert mul(g, inv) == {0: 1}
            assert conjugate(e) == scale(e, t*t)
            assert conjugate(f) == scale(f, 1/(t*t))
            for j in range(n):
                if j not in (0, 2):
                    assert conjugate({1 << j: 1}) == {1 << j: 1}
    print("Clifford polarization signs and the two-weight action checked for dimensions 3 to 12.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    elliptic()
    torus()
    clifford()
