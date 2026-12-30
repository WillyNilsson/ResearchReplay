"""Exact finite checks for Sections 3 to 5 of signs.tex.

Willy Nilsson, with substantial AI assistance.
This models truncated polynomial identities. It does not construct geometric
examples, verify a Weil cohomology, or substitute for the proof.
"""
from functools import lru_cache
from fractions import Fraction
from math import comb, factorial
from itertools import product


def multiply(x, z, c):
    """Coefficients of a product in Q[y] / (y^2 + c)."""
    return x[0]*z[0] - c*x[1]*z[1], x[0]*z[1] + x[1]*z[0]


def scale(x, t):
    return x[0]*t, x[1]*t


def add(x, z):
    return x[0]+z[0], x[1]+z[1]


def subtract(x, z):
    return add(x, scale(z, -1))


def power(x, n, c):
    r = 1, 0
    for _ in range(n):
        r = multiply(r, x, c)
    return r


def solve(v, w, b):
    """Return p,q such that p*v+q*w+b = 0."""
    det = v[0]*w[1] - v[1]*w[0]
    assert det
    return (Fraction(w[0]*b[1] - w[1]*b[0], det),
            Fraction(v[1]*b[0] - v[0]*b[1], det))


def weights(r, s, a, b):
    """Incident w exponents in the product of two twists, before perturbation."""
    p, q = a
    u, v = b
    return {(0, 0): 1, (1, 0): r*p + s*q, (0, 1): r*u + s*v,
            (1, 1): r*(r-1)*p*u + s*(s-1)*q*v + r*s*(p*v + q*u)}


@lru_cache(maxsize=None)
def local(d, s, alpha, a, b):
    """Edge matrix with a formal global shift U in both twists.

    A row records incoming occupancy of the left line and a column
    records outgoing occupancy of the right line. Weights include
    d!/(d-h)! and l!/(l-z)! for later substitution of U. The coefficient
    of H in the unperturbed twist is set to 1 in these tests.
    """
    l = 2*s - d - 1
    matrix = {}
    for r, t, offset, factor in ((s, s, 0, (1, 0)),
                                (s-d, s, d, (0, alpha)),
                                (s, s-d, d, (0, -alpha))):
        for (u, v), weight in weights(r, t, a, b).items():
            if not weight:
                continue
            n = r + t - u - v
            # Expand (H+z+U)^n times H^offset.
            for h in range(d - offset + 1):
                for z in range(min(l, n-h)+1):
                    q = n - h - z
                    w = weight*comb(n, h)*comb(n-h, z)
                    w *= factorial(d)//factorial(d-h-offset)
                    w *= factorial(l)//factorial(l-z)
                    term = scale(factor, w)
                    for incoming in range(2-u):
                        index = incoming, v, q
                        matrix[index] = add(matrix.get(index, (0, 0)), term)
    return {i: x for i, x in matrix.items() if x != (0, 0)}


def cyclic(d, s, alpha, m, c, a0, a, b):
    """Trace of matrix product, then set U = eps * sum_j(H_j+z_j+w_j).

    For a surviving monomial of U-degree q, the unfilled capacities sum
    to q. The missing w factorials all equal one. This produces the full
    coefficient polynomial in eps, returned in increasing order.
    """
    state = {(0, 0, 0): (1, 0), (1, 1, 0): (1, 0)}
    for j in range(m):
        nxt = {}
        edge = local(d, s, alpha, a if j else a0, b)
        for (start, pos, r), x in state.items():
            for (prev, end, t), y in edge.items():
                if prev == pos:
                    k = start, end, r + t
                    nxt[k] = add(nxt.get(k, (0, 0)), multiply(x, y, c))
        state = nxt
    denom = (factorial(d)*factorial(2*s-d-1))**m
    out = []
    for q in range(2*s*m+1):
        trace = add(state.get((0, 0, q), (0, 0)), state.get((1, 1, q), (0, 0)))
        v = scale(trace, factorial(q))
        assert not (v[0] % denom or v[1] % denom)
        out.append((v[0]//denom, v[1]//denom))
    return out


def evaluate(poly, denominator):
    """Common denominator cleared for eps = 1 / denominator."""
    out = 0, 0
    for v in poly:
        out = add(scale(out, denominator), v)
    return out


def check_cycle(d, s, c, den, m):
    D = s * comb(2*s-1, d)
    alpha = 2*D//d
    E = d*alpha
    assert E == 2*D
    a = 2*den-1, 2*den+1
    b = 2*den, 2*den
    # F(a) / F(b) = 1 + y/den.
    def F(t):
        return D*(t[0]+t[1]), -E*(t[0]-t[1])

    assert F(a) == (4*D*den, 4*D) and F(b) == (4*D*den, 0)
    z = power(F(a), m-1, c)
    assert z[0] < 0 and den*abs(z[1]) < -z[0]
    polys = []
    for a0 in ((0, 0), (1, 0), (0, 1), (2, 3)):
        poly = cyclic(d, s, alpha, m, c, a0, a, b)
        expected = add(multiply(z, F(a0), c), power(F(b), m, c))
        assert poly[0] == expected
        polys.append(poly)

    for const, col1, col2, test in zip(*polys):
        v, w = subtract(col1, const), subtract(col2, const)
        assert test == add(const, add(scale(v, 2), scale(w, 3)))
    for denominator in (10**5, 10**7):
        const, col1, col2, test = map(lambda p: evaluate(p, denominator), polys)
        v, w = subtract(col1, const), subtract(col2, const)
        p, q = solve(v, w, const)
        assert p > 0 and q > 0
        assert add(add(const, scale(v, p)), scale(w, q)) == (0, 0)
        assert add(add(test, scale(v, p-2)), scale(w, q-3)) == (0, 0)
    return len(poly)


def check_wedge():
    """Compute W against the tensor-product form directly."""
    count = 0
    for e, b, t in product(range(9), range(-4, 5), range(-5, 6)):
        q = ((0, b), (b, t))
        terms = [(0, 1, 1), (1, 0, -1)]
        raw = sum(v*w*q[i][k]*q[j][l] for i, j, v in terms for k, l, w in terms)
        value = Fraction(raw, comb(2*e, e))
        assert value == Fraction(-2*b*b, comb(2*e, e))
        assert (value < 0) == bool(b)
        count += 1
    return count


def check_exterior():
    """Check [contraction, multiplication] on exterior basis monomials."""
    count = 0
    for g in range(1, 8):
        pairs = [3 << (2*i) for i in range(g)]
        for x in range(1 << (2*g)):
            result = {}
            for p in pairs:
                if x & p == 0:
                    y = x | p
                    for q in pairs:
                        if y & q == q:
                            k = y ^ q
                            result[k] = result.get(k, 0) + 1
                if x & p == p:
                    y = x ^ p
                    for q in pairs:
                        if y & q == 0:
                            k = y | q
                            result[k] = result.get(k, 0) - 1
            assert result.get(x, 0) == g - x.bit_count()
            assert all(not v for k, v in result.items() if k != x)
            count += 1
    return count


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so assertions are active")
    cases = [(1, 2, 8), (2, 3, 8), (3, 4, 9), (5, 4, 7), (7, 5, 7), (10, 6, 7)]
    lengths = [check_cycle(d, 3*d, c, den, m)
               for d in (2, 3, 4) for c, den, m in cases]
    print(f"{len(lengths)} cycles, {sum(lengths)} affine coefficient checks, "
          f"{2*len(lengths)} exact positive perturbations")
    print(f"{check_wedge()} wedge identities, {check_exterior()} exterior basis checks")


if __name__ == "__main__":
    main()
