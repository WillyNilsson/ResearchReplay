"""Exact finite checks for the gamma rank and Stirling arguments.

Only Python's standard library is needed. The input pair (a,b) represents
the offset a*p+b, where p is a nonconstant formal periodic element.
The finite checks do not prove the infinite independence assertions.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import product


def offset(a, b):
    return Q(a), Q(b) % 1


def orbit(n, c):
    """Row for n*F + c, with c=(a,b) as in the header."""
    a, b = map(Q, c)
    if n < 0:
        terms = orbit(-n, (-a, 1-b))
        return Counter({j: -v for j, v in terms.items()})
    return Counter(offset(a/n, (b+j)/n) for j in range(n))


def rank(rows):
    a = [list(map(Q, row)) for row in rows]
    i = 0
    for j in range(len(a[0])):
        pivot = next((k for k in range(i, len(a)) if a[k][j]), None)
        if pivot is None:
            continue
        a[i], a[pivot] = a[pivot], a[i]
        lead = a[i][j]
        a[i] = [x/lead for x in a[i]]
        for k in range(i+1, len(a)):
            if a[k][j]:
                a[k] = [x-a[k][j]*y for x, y in zip(a[k], a[i])]
        i += 1
    return i


def rank_test():
    # Normalizing F = t*(F_new - p/5 + 2/7) means each old
    # column splits into a block of abs(t) new columns with equal signs.
    count = 0
    for n, a, b, t in product(range(-6, 7), (0, Q(1, 3), -1),
                              (0, Q(1, 2), Q(2, 5)), range(-5, 6)):
        if not n or not t:
            continue
        direct = orbit(n*t, (a-Q(n*t, 5), b+Q(2*n*t, 7)))
        split = Counter()
        for (u, v), sign in orbit(n, (a, b)).items():
            for j, value in orbit(t, (u-Q(t, 5), v+Q(2*t, 7))).items():
                split[j] += sign*value
        assert split == direct
        count += 1
    rows = [orbit(1, (1, 0)), orbit(1, (1, Q(1, 2))),
            orbit(2, (2, 0)), orbit(-1, (-1, 1)), orbit(1, (0, 0))]
    columns = sorted(set().union(*rows))
    matrix = [[row[j] for j in columns] for row in rows]
    assert rank(matrix) == 3
    print("Signed row subdivision identities:", count)
    print("Rows for F+p, F+p+1/2, 2F+2p, 1-F-p, F:", matrix)
    print("Rank:", rank(matrix))


def separation_test(order):
    # Test the leading and subordinate separation in Proposition 6.
    # g_i = r_i * P + c_i + a_i/Y, with c_i in {0, 1/2}.
    # The entries are Laurent polynomials in the formal exponential
    # q = exp(-2*pi*i/Y), specialized to q=2. This only tests a minor,
    # and makes no numerical approximation to an analytic exponential.
    data = [(1, 0, 1), (1, 1, 1), (2, 0, 3), (-3, 1, 2)]
    rows = []
    for h in range(1, 12*(order+1)+1):
        row = []
        for r, twice_c, a in data:
            if h % r:
                row += [0]*(order+1)
                continue
            m = h//r
            common = r*((-1) if m*twice_c % 2 else 1)*Q(2)**(m*a)
            # The omitted powers of -2*pi*i rescale the columns.
            row += [common*m**(j+2) for j in range(order+1)]
        rows.append(row)
    got = rank(rows)
    assert got == len(data)*(order+1)
    print("Order %d, %d pole indices, separation rank %d of %d" %
          (order, len(rows), got, len(rows[0])))


def composition_test():
    # For single monomials f=X^(-l), h=Y^(-r) and X=Y^d,
    # compare the binomial coefficient in f(X+Xh) with the
    # transformed Taylor term in formula (6). In normalized Borel
    # coordinates the factor (-xi)^m shifts the index by m with
    # weight (-1)^m Gamma(l+m)/Gamma(l). The m-fold convolution
    # adds r*m/d to the index. Differentiating m times subtracts m.
    from math import comb, factorial
    tests = 0
    for d, r, l, m in product(range(1, 8), range(1, 10),
                              range(1, 9), range(1, 15)):
        index = Q(l+m)+Q(r*m, d)
        assert index > m and d*(index-m) == d*l+r*m
        weight = Q((-1)**m*factorial(l+m-1), factorial(l-1)*factorial(m))
        assert weight == (-1)**m*comb(l+m-1, m)
        tests += 1
    print("Ramified monomial substitutions:", tests)


if __name__ == "__main__":
    rank_test()
    composition_test()
    for j in (0, 1, 3, 5):
        separation_test(j)

