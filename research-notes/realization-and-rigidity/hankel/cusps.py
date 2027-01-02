"""Direct determinant check at the two resonant cusps.

The nome is q=w**4, the vertical multiplier is d=2 or 3. Arithmetic is
rational, with integer arithmetic after clearing the denominators of each
matrix. Keep every coefficient of each entry through the proposed order.
This uses the strip Fourier expansion directly, without kernel splitting
or Schur complements. Requires SymPy for the elementary Taylor coefficients.
"""
from functools import lru_cache
from itertools import product
from math import factorial, gcd, lcm
import sympy as sp

x = sp.symbols("x")


def a(n):
    return (n+1)//2 if n % 2 else -n//2


def levels(n):
    a0, a1, a2, a3 = map(a, n)
    L0 = max(a0+a1-1, -a0-a1, a2+a3-1, -a2-a3)
    L1 = max(abs(a0-a1), abs(a2-a3))
    return L0, L1


def power(n, eps):
    u, v = levels(n)
    return 2*v*v if eps else 2*u*(u+1)


@lru_cache(None)
def horizontal(eps, half, order):
    # z is measured in units x=pi*i*z. At half offsets and eps=1,
    # use conjugation by i on the second site to remove phases.
    if half:
        f = 1/sp.cosh(x) if eps else sp.tanh(x)
    else:
        f = (1/sp.sinh(x) if eps else sp.coth(x))-1/x
    return factorial(order)*f.series(x, 0, order+1).removeO().expand().coeff(x, order)


@lru_cache(None)
def entry(i, k, j, l, eps, d, high):
    m = k+l
    half = i % 2 - j % 2
    vertical = i//2 - j//2
    a = [sp.Integer(0) for _ in range(high+1)]
    if not vertical:
        a[0] += horizontal(eps, half != 0, m)
    if eps == 0 and m == 0:
        a[0] += sp.Rational(1+d, 1-d)-(1 if vertical else 0)

    def wave(r):
        return (-1 if ((r+eps)*half//2) % 2 else 1)*r**m

    # r=2*ell. Powers of w are 2*r times the nome index, shifted
    # by r for the vertical half-translation.
    for r in range(2-eps, high+1, 2):
        for h in range(1, high//r+1):
            t = r*(2*h-abs(vertical))
            if t > high:
                break
            a[t] += 2*(d**h*wave(-r)-sp.Rational(1, d**(h-abs(vertical)))*wave(r))
    scale = sp.Rational((-1)**l, d if vertical < 0 else 1)
    return tuple((h, c*scale) for h, c in enumerate(a) if c)


def determinant(n, eps, d):
    I = [(i, k) for i in range(4) for k in range(n[i]-1, -1, -2)]
    high = power(n, eps)
    mat = [[entry(i, k, j, l, eps, d, high) for j, l in I] for i, k in I]
    denom = lcm(*(int(c.q) for row in mat for f in row for _, c in f))
    mat = [[[(p, int(c*denom)) for p, c in f] for f in row] for row in mat]
    minors = {0: {0: 1}}
    for row in mat:
        large = {}
        for bit, val in minors.items():
            for j, f in enumerate(row):
                if bit & (1 << j) or not f:
                    continue
                sign = -1 if (bit >> j).bit_count() % 2 else 1
                sub = large.setdefault(bit | (1 << j), {})
                for p, c in f:
                    for q, b in val.items():
                        if p+q <= high:
                            sub[p+q] = sub.get(p+q, 0)+sign*b*c
        minors = large
    coeffs = minors.get((1 << len(I))-1, {})
    assert [j for j, c in coeffs.items() if c] == [high], (n, eps, d, coeffs)
    return sp.Rational(coeffs[high], denom**len(I))


def leading(n, eps, d):
    # Matrix constants in units x=pi*i*z. 
    factor = sp.Integer(1)
    for k in n:
        ind = list(range(k-1, -1, -2))
        factor *= sp.Matrix([[sp.Rational((-1)**(i+1), i+j+1)
                              for j in ind] for i in ind]).det()
    A, B = (n[:2], n[2:])
    DA, DB = [a(i)+(-1)**eps*a(j) for i, j in (A, B)]
    delta = 1-eps
    L = levels(n)[eps]
    v = 2*L+delta
    factor *= (sp.Rational(-1, d)**L
               * sp.Integer(1-d)**(abs(DA+DB-delta)-delta)
               * sp.Integer(1+d)**abs(DA-DB))
    for i, j in (A, B):
        u, r = levels((i, j, 0, 0))
        M = (i*(i+1)+j*(j+1))//2
        factor *= (-1)**M*v**r
        for k in range(u):
            factor *= (v*v-(2*k+1)**2)**(u-k)
        for k in range(1, r):
            factor *= (v*v-4*k*k)**(r-k)
    return factor


def count(n, L):
    def totient(m):
        return sum(gcd(i, m) == 1 for i in range(1, m+1))
    psi = sum(gcd(i, j, L) == 1 for i in range(L) for j in range(L))
    M = sum(k*(k+1)//2 for k in n)
    result = sp.Rational(M*psi, 4)
    for i in (1, 2, 3):
        other = [j for j in (1, 2, 3) if j != i]
        u, v = levels([n[0], n[i], n[other[0]], n[other[1]]])
        result -= totient(L)*(u*(u+1)//2)
        if L % 2 == 0:
            result -= totient(L//2)*v*v
    assert result >= 0 and result.is_Integer
    return int(result)



def missing(n, L):
    from collections import Counter
    if L == 6:
        return sorted(n) == [0, 0, 0, 1]
    if L not in (3, 4):
        return False
    for k, multiplicity in Counter(n).items():
        if multiplicity < 3:
            continue
        rare = sum(n)-3*k
        if L == 4 and (k == 0 or abs(rare-k) == 1):
            return True
        if L == 3 and a(rare) in (0, 3*a(k), 3*a(k)-1):
            return True
    return False


def projective(n, R):
    phi = sum(gcd(i, R) == 1 for i in range(1, R+1))
    psi = sum(gcd(i, j, R) == 1 for i in range(R) for j in range(R))
    M = sum(k*(k+1)//2 for k in n)
    b = sorted(n, reverse=True)
    if sum(n) % 2:
        g = max(b[0], (sum(n)+1)//2)
    else:
        g = max(b[0], sum(n)//2-b[-1])
    return M*psi-(M+g*(g+1))*phi


def main():
    samples = [(1, 0, 0, 0), (1, 1, 1, 1), (2, 1, 2, 0),
               (3, 3, 3, 3), (3, 2, 4, 1), (4, 4, 0, 3),
               (1, 2, 3, 4), (5, 0, 0, 0), (5, 4, 1, 0)]
    all_tests = set(product(range(4), repeat=4)) | set(samples)
    all_tests.remove((0, 0, 0, 0))
    done = 0
    for n in sorted(all_tests):
        for eps in (0, 1):
            for d in (2, 3):
                c = determinant(n, eps, d)
                pred = leading(n, eps, d)
                assert c == pred, (n, eps, d, c, pred)
                done += 1
    print("Direct rational order and leading-coefficient checks:", done)
    print("weights | two orders in w | predicted level-two counts for orders 3..10")
    for n in samples:
        print(n, (power(n, 0), power(n, 1)), [count(n, j) for j in range(3, 11)])
    from itertools import combinations_with_replacement
    cases = 0
    for L in range(3, 11):
        for n in combinations_with_replacement(range(12), 4):
            if any(n):
                assert (count(n, L) == 0) == missing(n, L)
                cases += 1
    print("Arithmetic checks of absence classification:", cases)
    for n in samples:
        for R in range(2, 13):
            total = count(n, 2*R)+(count(n, R) if R % 2 else 0)
            assert total == projective(n, R)
    print("Projective-order identity checked for orders 2 through 12 on all table rows")


if __name__ == "__main__":
    main()
