"""Independent finite tests for jets.tex, using only Python 3.9+.

The substitution identities use the nonreduced group scheme throughout.
Counting ordinary rational points of mu_p would miss all the infinitesimal
conditions. The multiplicity check calculates exact monomial lengths.
"""
from itertools import product
from math import comb, gcd, prod


def transformation(p, u, n):
    """Coefficient of s^n in x((1+us)t+s), as a matrix on jets."""
    def coefficient(i, j):
        r = n-(j-i)
        if i > j or r < 0 or r > i:
            return 0
        return comb(j, i)*comb(i, r)*pow(u, r, p) % p
    return [[coefficient(i, j) for j in range(p)] for i in range(p)]


def compose(left, right, p):
    return [[sum(x*y for x, y in zip(row, col)) % p
             for col in zip(*right)] for row in left]


def apply(matrix, jet, p):
    return [sum(x*y for x, y in zip(row, jet)) % p for row in matrix]


def power_coefficient(n, i, j, u, p):
    """Coefficient of s^i r^j in (s+r+usr)^n."""
    mixed = i+j-n
    if n < max(i, j) or mixed < 0:
        return 0
    return comb(n, mixed)*comb(n-mixed, n-i)*pow(u, mixed, p) % p


def check_substitutions(p):
    for u in range(p):
        matrices = [transformation(p, u, n) for n in range(p)]
        for i, j in product(range(p), repeat=2):
            c = [power_coefficient(n, i, j, u, p) for n in range(p)]
            total = [[sum(c[n]*matrices[n][r][k] for n in range(p)) % p
                      for k in range(p)] for r in range(p)]
            assert compose(matrices[i], matrices[j], p) == total
        D = matrices[1]
        power = matrices[0]
        for _ in range(p):
            power = compose(power, D, p)
        assert power == [[pow(u, p-1, p)*a % p for a in row] for row in D]

    # At u=1, (1+t)^i transforms through (1+s)^i, including i=0.
    for i, n in product(range(p), repeat=2):
        jet = [comb(i, k) % p for k in range(p)]
        lhs = apply(transformation(p, 1, n), jet, p)
        rhs = [comb(i, n)*c % p for c in jet]
        assert lhs == rhs
    return p**3


def check_scaling(p):
    """Exhaust the one-variable jets with zero constant coefficient."""
    tested = 0
    for high in product(range(p), repeat=p-1):
        if not any(high):
            continue
        jet = (0,)+high
        D = [((i+1)*jet[i+1]) % p for i in range(p-1)] + [0]
        E = [(i*c) % p for i, c in enumerate(jet)]
        j = max(i for i, c in enumerate(jet) if c)
        assert D[j] == 0 and E[j] != 0 and D[j-1] != 0
        assert gcd(*(i for i, c in enumerate(jet) if c)) % p != 0
        # The highest nonzero derivative with respect to the jet parameter
        # also guarantees freeness for every u.
        assert any(D)
        tested += 1
    assert tested == p**(p-1)-1
    return tested


def exponents(p):
    """All minimal monomials of weight one in one copy of each weight."""
    answer = []
    for u in product(range(p), repeat=p-1):
        if sum((i+1)*x for i, x in enumerate(u)) % p != 1:
            continue
        if not any(all(a <= b for a, b in zip(v, u)) for v in answer):
            answer.append(u)
    return answer


def lengths(p, d, limit):
    """L(n)=length of the quotient by I^n, for 0 <= n <= limit.

    The state t contains total exponents within each weight block. A
    monomial at t belongs to I^m iff m weight-one monomials can be packed
    into t. The counts for d variables of each weight use stars and bars.
    """
    bounds = [pow(w, -1, p)*limit for w in range(1, p)]
    strides = [prod(bounds[i+1:]) for i in range(p-1)]
    moves = [(v, sum(a*b for a, b in zip(v, strides))) for v in exponents(p)]
    state = bytearray(prod(bounds))
    assert sum(bounds) < 255
    counts = [0]*limit
    for idx, t in enumerate(product(*(range(n) for n in bounds))):
        packed = 0
        for v, offset in moves:
            if all(x >= y for x, y in zip(t, v)):
                packed = max(packed, 1+state[idx-offset])
        state[idx] = packed
        if packed < limit:
            counts[packed] += prod(comb(q+d-1, d-1) for q in t)
    result = [0]
    for count in counts:
        result.append(result[-1]+count)
    return result


def check_multiplicity(p, d):
    a = (p-1)*d
    data = lengths(p, d, a+3)
    for _ in range(a):
        data = [j-i for i, j in zip(data, data[1:])]
    assert len(set(data[-3:])) == 1
    mult = data[-1]
    assert mult*(prod(range(1, p))**d) % p == 1
    if p == 2:
        assert mult == 1
    if p == 3:
        assert mult == 2**d
    print("p=%d, d=%d, last three differences of order %d: %s"
          % (p, d, a, data[-3:]))


if __name__ == "__main__":
    print("group-law coefficient matrices:",
          sum(check_substitutions(p) for p in (2, 3, 5, 7, 11)))
    print("nonconstant jet tails:",
          sum(check_scaling(p) for p in (2, 3, 5, 7)))
    for p, ds in [(2, (1, 4, 17)), (3, (1, 2, 5, 9)), (5, (1, 2))]:
        for d in ds:
            check_multiplicity(p, d)

