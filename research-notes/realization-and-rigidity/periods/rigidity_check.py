#!/usr/bin/env python3
"""Finite algebra checks for Energy rigidity for two elliptic periods.

Python 3.10+ standard library. Run normally so assertions are enabled.
These checks do not prove any analytic continuation or growth assertions.
"""
from fractions import Fraction as Q
from math import comb, factorial
from collections import defaultdict


def addto(f, g, scale=1):
    for i, c in g.items():
        f[i] = f.get(i, Q(0)) + scale * c
        if not f[i]:
            del f[i]
    return f


def mul(f, g, cutoff=None):
    out = defaultdict(Q)
    for i, c in f.items():
        for j, d in g.items():
            if cutoff is None or i + j <= cutoff:
                out[i + j] += c * d
    return {i: c for i, c in out.items() if c}


def riccati(v, n):
    # Formal Laurent polynomials in x, with spatial derivative D x = x.
    result = [{}, {m: c / 2 for m, c in v.items()}]
    for j in range(1, n):
        value = {m: -m*c/2 for m, c in result[j].items() if m}
        for a in range(1, j):
            addto(value, mul(result[a], result[j-a]), Q(-1, 2))
        result.append(value)
    return result


def characteristic(v, n):
    # Independently integrate the characteristic recursion (5).
    # B[d][j] is d-th Picard term, coefficient of eta^j/j!.
    # The outer shift of an x^m term introduces exp(-m*(eta-zeta)/2).
    terms = [[{m: c/2 * Q(-m, 2)**j for m, c in v.items()
               if m or not j} for j in range(n)]]
    for d in range(1, (n+1)//2):
        layer = [{} for _ in range(n)]
        for left in range(d):
            right = d-1-left
            for j in range(2*left, n):
                for k in range(2*right, n-j-2):
                    prod = mul(terms[left][j], terms[right][k])
                    for m, c in prod.items():
                        for h in range(n-j-k-2):
                            # Both beta integrals cancel the factorials.
                            term = Q(-1, 2)*c*Q(-m, 2)**h
                            if term:
                                addto(layer[j+k+h+2], {m: term})
        # At minimum degree, no shift factors beyond the constant occur.
        base = {0: Q(1)}
        for _ in range(d+1):
            base = mul(base, v)
        catalan = comb(2*d, d)//(d+1)
        assert layer[2*d] == addto({}, base, Q((-1)**d*catalan, 2**(2*d+1)))
        terms.append(layer)
    total = [{} for _ in range(n)]
    for layer in terms:
        for j, coeff in enumerate(layer):
            addto(total[j], coeff)
    return total


def composition(g, f, n):
    # Ordinary coefficients of g(k+f(k)), tails in k^(-1).
    # Direct negative binomial evaluation, independent of Borel convolution.
    total = {}
    shifted = {d+1: c for d, c in f.items()}
    for p, cp in g.items():
        power = {p: cp}
        for j in range(n+1):
            addto(total, power, (-1)**j*comb(p+j-1, j))
            power = mul(power, shifted, n)
            if not power:
                break
    return total


def inverse_tail(f, n):
    # Eq. (6) in Borel-normalized coefficients. Recover ordinary terms.
    h, power = {}, {0: Q(1)}
    for j in range(1, n+1):
        power = mul(power, f, n)
        for p, c in power.items():
            idx = p + j - 1
            if idx <= n:
                borel = -c / (factorial(j)*factorial(p-1))
                addto(h, {idx: borel * factorial(idx-1)})
    return h


def borel_comp(g, f, n):
    # Eq. (7), f^j followed by one convolution in Borel normalization.
    total = dict(g)
    power = {0: Q(1)}
    for j in range(1, n+1):
        power = mul(power, f, n)
        for p, cp in g.items():
            for d, cd in power.items():
                idx = p+j+d
                if idx > n:
                    continue
                beta = Q(factorial(p+j-1)*factorial(d-1), factorial(idx-1))
                borel = ((-1)**j)*cp*cd*beta/(factorial(j)*factorial(p-1)*factorial(d-1))
                addto(total, {idx: borel*factorial(idx-1)})
    return total


def root_tail(delta, n):
    # sqrt(k^2+delta)-k
    out = {}
    c = Q(1)
    for j in range(1, (n+1)//2 + 1):
        c *= (Q(1, 2) - j+1)*delta/j
        out[2*j-1] = c
    return out


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so assertions are enabled")
    n = 15
    v = {-2: Q(4, 3), -1: Q(-7, 5), 0: Q(9, 4), 1: Q(2), 3: Q(1, 3)}
    series = riccati(v, n)
    assert characteristic(v, n) == series[1:]
    print(f"Riccati vs characteristic integral and Catalan leading terms through r_{n}: pass")
    assert all(0 not in series[j] for j in range(2, n+1, 2))
    print("All even-index spatial constant terms vanish: pass")
    delta = Q(-11, 7)
    moved = riccati(addto(dict(v), {0: delta}), n)
    root = root_tail(delta, n)
    for frequency in sorted(set().union(*(row.keys() for row in series+moved))):
        original = {j: row[frequency] for j, row in enumerate(series) if frequency in row}
        expected = {j: row[frequency] for j, row in enumerate(moved) if frequency in row}
        composed = composition(original, root, n)
        if frequency == 0:
            addto(composed, root)
        assert composed == expected
    print(f"Full Riccati coefficients after energy translation by {delta}: pass")
    n = 30
    f = {1: Q(1, 2), 2: Q(-5, 6), 5: Q(3, 5), 7: Q(-2)}
    g = {1: Q(-5, 2), 3: Q(2, 9), 4: Q(7, 3)}
    h = inverse_tail(f, n)
    assert not addto(composition(h, f, n), f)
    assert not addto(composition(f, h, n), h)
    assert borel_comp(g, f, n) == composition(g, f, n)
    print(f"Borel reversion in both orders and composition through k^(-{n}): pass")
    # Mixed signs in the free two-trace example. All units here are pi.
    # U=1 gives k-l in 2i Z, V=i gives i(k+l) in 2i Z.
    for a in range(1, 20):
        for b in range(1, 20):
            k, l = complex(a, b), complex(a, -b)
            assert k-l == 2j*b and 1j*(k+l) == 2j*a
            assert k*k-l*l == 4j*a*b
    print("361 free trace coincidences with mixed signs, exact integer coordinates: pass")


if __name__ == "__main__":
    main()
