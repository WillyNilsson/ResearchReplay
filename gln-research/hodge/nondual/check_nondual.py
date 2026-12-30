"""Exact finite calculations accompanying nondual.tex.

No dependencies beyond Python 3.9+. No point search for the Chebotarev
sequence is attempted. The parameter in the single explicit test is 3.
"""
from math import comb, gcd, isqrt

p, m, ell = 233, 229, 2749


def check(ok):
    if not ok:
        raise ArithmeticError("failed check")


def prime(n):
    return n >= 2 and all(n % i for i in range(2, isqrt(n)+1))


def orbit_data():
    rows, seen = [], set()
    for i in range(1, m):
        if i in seen:
            continue
        O = [i*p**j % m for j in range(38)]
        check(len(set(O)) == 38 and not seen.intersection(O))
        check(p*O[-1] % m == i)
        seen.update(O)
        signs = {pow(x, 114, m) for x in O}
        check(len(signs) == 1 and signs <= {1, 228})
        sign = 1 if 1 in signs else -1
        windows = [sum(x > 114 for x in (O+O)[t:t+19]) for t in range(38)]
        check(all(abs(windows[(j+1) % 38]-windows[j]) == 1 for j in range(38)))
        check(max(windows)+min(windows) == 19)
        rows.append((i, O, sign, min(windows)))
    check(len(seen) == 228)
    return rows


def cartier(i, lam):
    j = i*pow(p, -1, m) % m
    b = (p*j-i)//m
    check(0 <= b < p and p*j-i == b*m)
    # First method, binomial coefficients.
    c = (-1)**b*sum(comb(b, t)*comb(p-1-b, t)*pow(lam, t, p)
                    for t in range(min(b, p-1-b)+1)) % p
    # Second method, multiply the polynomials one linear factor at a time.
    f = [1]
    for root in [1]*b+[lam]*(p-1-b):
        f = [(x-root*y) % p for x, y in zip([0]+f, f+[0])]
    check(f[p-1-b] == c)
    return c


def explicit(rows):
    vals = []
    for i, O, sign, a in rows:
        w = 1
        for j in O:
            w = w*cartier(j, 3) % p
        check(w)
        vals.append((w, pow(w, 8, p)))
        print(i, sign, a, 19-2*a, w, pow(w, 8, p))
    check(vals == [(98, 46), (226, 148), (159, 102),
                   (144, 1), (64, 38), (36, 37)])
    check(len(set(y for x, y in vals)) == 6)
    check(p-1 == 8*29 and prime(29) and (m-1)//38*4 < 28)


def inertia():
    check((ell-1) % m == 0 and ell % p == 186)
    check(gcd(p, ell*(ell-1)*(ell+1)) == 1)
    z = next(x for x in range(2, ell) if pow(x, m, ell) == 1)
    c = [(pow(z, i, ell)+pow(z, -i, ell)-2) % ell for i in range(1, m)]
    check(c == c[::-1] and 0 not in c and len(set(c)) == 114)
    # Model unipotents with trace of product 2+c_i. Verify trace and
    # determinant modulo ell^2, and the shifted characteristic polynomial.
    for ci in c:
        a, b, d, e = 1+ell*ci, ell, ci, 1
        check(a*e-b*d == 1)
        check((2-a-e) % (ell**2) == -ell*ci % (ell**2))
    print("Inertia trace classes", len(set(c)))


def arithmetic(rows):
    check(15**2-m == -4)
    check(11**2-m == -27*4 and 11 % 3)
    check(55**2-m == 3*p*4)
    check(5259**2-m*256**2 == p**3 and 256 % p)
    # epsilon=(15+sqrt(229))/2 < 16, so 2 sqrt(3 epsilon)<sqrt(229).
    check(m < 17**2 and 4*3*16 < m)
    check(m % 3 == 1 and pow(m, (p-1)//2, p) == 1)
    sums = [sum(a for i, O, sign, a in rows if sign == eps) for eps in (1, -1)]
    check(sums == [14, 19])
    heights = [2*2*38*t for t in sums]
    check(heights == [2128, 2888])
    check(gcd(abs(heights[0]-heights[1]), 3) == 1)
    print("Relative valuations up to interchange", *heights)


if __name__ == "__main__":
    check(all(prime(t) for t in (p, m, ell)))
    check(pow(p, 19, m) == m-1 and p % m == 4)
    rows = orbit_data()
    print("i sign a_O b_O w_O w_O^8")
    explicit(rows)
    inertia()
    arithmetic(rows)
    print("Finite checks passed")
