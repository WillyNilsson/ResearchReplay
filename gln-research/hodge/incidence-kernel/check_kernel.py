"""Finite exact checks for kernel.tex. Requires only standard Python 3."""
from collections import Counter
from itertools import product
from math import gcd


def require(ok):
    if not ok:
        raise ArithmeticError("identity failed")


def mul(f, g, p):
    h = [0] * (len(f) + len(g) - 1)
    for i, a in enumerate(f):
        for j, b in enumerate(g):
            h[i + j] += a * b
    return [c % p for c in h]


def power(f, e, p):
    h = [1]
    while e:
        if e % 2:
            h = mul(h, f, p)
        e //= 2
        f = mul(f, f, p)
    return h


def invertible(h, p):
    h = [row[:] for row in h]
    n = len(h)
    for j in range(n):
        k = next((i for i in range(j, n) if h[i][j]), None)
        if k is None:
            return False
        h[j], h[k] = h[k], h[j]
        for i in range(j + 1, n):
            h[i] = [(h[j][j]*x - h[i][j]*y) % p for x, y in zip(h[i], h[j])]
    return True


def cartier(p, m, i, f1, f2):
    a = len(f1) - 1
    d = gcd(m, 2)
    s = (i*d) % m
    b = p - (p + 1)*i//m
    e = p - (p + 1)*s//m
    require(s and 0 <= b < p and 0 <= e < p)
    # Check extraction of the p-th power against the original basis.
    require(p*(m-i) - i == b*m)
    require(d*i//m - p*(d*(m-i)//m) + d*b == e)
    f = [0]*b + mul(power(f1, e, p), power(f2, p-1-e, p), p)

    def coeff(j):
        return f[j] if 0 <= j < len(f) else 0

    return [[coeff(p*(u+1)-1-v) for v in range(a)] for u in range(a)]


def pair_strata(m, d):
    count = 0
    for a, b in product({1, -1, d, -d, -2}, repeat=2):
        if not (a % m and b % m):
            continue
        ei = m//gcd(m, a)
        ej = m//gcd(m, b)
        sheets = gcd(m, gcd(a, b))
        require(d % sheets == 0)
        index = sum((a*x+b*y) % m == 0 for x in range(ei) for y in range(ej))
        require(index == gcd(ei, ej) > 1)
        require(index*(m//sheets) == ei*ej)
        count += 1
    return count


def characters(p, m, d, indices):
    hol = set(range(1, (m+1)//2))
    require(hol.isdisjoint({m-j for j in hol}))
    require(hol | {m-j for j in hol} == set(indices))
    require({p*j % m for j in hol} == {m-j for j in hol})
    # For eta a primitive m-th root, sum of eta^(i*j) over I is
    # m*[m|i] - d*[d|i]. Cross-check by the multiplicities of residues.
    for i in range(m):
        all_res = Counter({j: gcd(i, m) for j in range(0, m, gcd(i, m))})
        omitted = Counter(i*j % m for j in range(0, m, m//d))
        require(Counter(i*j % m for j in indices) == all_res - omitted)
        if i:
            fixed = 2 + sum((i-j) % m == 0 for j in range(0, m, d))*d
            require(2-fixed == -d*(i % d == 0))
    # Intersection polynomial after erasing -mp times the identity
    # must vanish modulo the norm of the rational quotient.
    gram = [p*(d*(i % d == 0)-m*(i == 0)) for i in range(m)]
    gram[0] += m*p
    require(gram == [p*d if i % d == 0 else 0 for i in range(m)])
    return len(indices)


def conic(p, m):
    # Work with denominators cleared, including at the bad charts.
    count = 0
    for B, r, s in product((1, 2, 5, 11), (-3, -1, 0, 1, 2, 3), (0, 1, 2, 3)):
        u = B*r - s**m
        v = s**m - B*r*r
        require(s**m*u*(u+v) == B*r*u*(r*u+v))
        if v % p:
            w = u*pow(v, -1, p) % p
            b = r*w % p
            z = s*pow(w*(w+1), (p+1)//m, p)
            require((pow(z, m, p) - B*w*(w+1)*b*(b+1)) % p == 0)
        count += 1
    return count


def main():
    c = Counter()
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43):
        for m in range(3, p+2):
            if (p+1) % m:
                continue
            d = gcd(m, 2)
            indices = [i for i in range(1, m) if i*d % m]
            c["(p,m) pairs"] += 1
            c["character lines"] += characters(p, m, d, indices)
            c["pair strata"] += pair_strata(m, d)
            c["conic substitutions"] += conic(p, m)
            for a in range(1, 5):
                # If p divides a use t^a+t+1, otherwise t^a+1.
                f = [1] + [0]*(a-1) + [1]
                if a % p == 0:
                    f[1] = 1
                for i in indices:
                    matrix = cartier(p, m, i, f, f)
                    require(invertible(matrix, p))
                    c["Cartier blocks at specialization"] += 1

    # Smooth a=1 examples. In F4 the two coefficients are xi and 1.
    # Record F4 elements as x + 2*y for x+y*xi.  xi^2 = xi+1.
    xi, xi_squared = 2, 3
    require(xi ^ xi_squared == 1)
    # The first block in char 2 for t+u is u, the second is 1.
    # Check both coefficient formulas on an F2 basis of evaluations.
    for u, v in product(range(2), repeat=2):
        require(cartier(2, 3, 1, [u, 1], [v, 1]) == [[u]])
        require(cartier(2, 3, 2, [u, 1], [v, 1]) == [[1]])
    require(cartier(3, 4, 1, [1, 1], [-1, 1]) == [[2]])
    require(cartier(3, 4, 3, [1, 1], [-1, 1]) == [[1]])
    for name in sorted(c):
        print(name, c[name])
    print("Small-example coefficients passed")


if __name__ == "__main__":
    main()
