"""Exact finite checks for good.tex. Run with Python 3.9 or later.

These check identities in the construction. They do not prove the
asymptotic estimates, the local-global theorem for conics or abc.
"""
from math import gcd, isqrt


def factors(n):
    n = abs(n)
    assert n
    p = 2
    while p * p <= n:
        while n % p == 0:
            yield p
            n //= p
        p += 1
    if n > 1:
        yield n


def sf(n):
    primes = set()
    for p in factors(n):
        primes.symmetric_difference_update([p])
    d = 1 if n > 0 else -1
    for p in primes:
        d *= p
    s = isqrt(n // d)
    assert n == d * s * s
    return d, s


def check_model(r, n, u, v, z):
    """Check equations in Z[sqrt(dn)] with arithmetic on pairs."""
    d, s = sf(r**3 - 1728)
    assert r % 8 == 7 and (r % 3 == 2 or r % 81 == 66)
    assert d % 8 == 7 and d % 3 == 2
    assert n % 24 == 1 and gcd(n, 6 * d) == 1 and sf(n)[0] == n
    assert all(pow(n, (p-1)//2, p) == 1 for p in factors(d))
    assert all(pow(-d, (p-1)//2, p) == 1 for p in factors(n))
    assert n*u*u - d*v*v == z*z and u % 12 == 0 and gcd(v, 6) == 1
    assert gcd(gcd(u, v), z) == 1
    m = d * n

    def mul(*args):
        a, b = 1, 0
        for t in args:
            c, e = (t, 0) if isinstance(t, int) else t
            a, b = a*c + m*b*e, a*e + b*c
        return a, b

    w = n*u, v
    assert mul(w, (n*u, -v)) == (n*z*z, 0)
    c4 = mul(r, n, w, w)
    c6 = mul(s, n, (0, 1), w, w, w)
    if c6[0] % 4 == 1:
        c6 = mul(-1, c6)
    delta = mul(n**3, *([w]*6))
    assert (c4[0] % 4, c4[1] % 4) == (1, 0)
    assert (c6[0] % 4, c6[1] % 4) == (3, 0)
    if r % 3 == 0:
        assert all(t % 3 == 0 for t in c4)
        assert all(t % 27 == 0 for t in c6)
    assert mul(c4, c4, c4) == mul(r**3, delta)
    assert mul(c6, c6) == mul(r**3-1728, delta)
    print(f"j={r**3}, D_K={4*m}, c4={c4}, c6={c6}")


def pq(m, z):
    p0, p, q0, q = -1, 1, 1, 1
    for _ in range(m):
        p0, p, q0, q = p, z*p-p0, q, z*q-q0
    return p, q


def check_polynomials():
    count = 0
    for m in range(120):
        k = 2*m+1
        a, _ = pq(m, 5)
        assert gcd(a, 6) == (1 if k % 3 else 6)
        if k % 3 == 0:
            continue
        residue = (53 * pow(a, -1, 72)) % 72
        for i in range(-10, 10):
            t = 72*i + residue
            z = 3*t*t + 2
            p, q = pq(m, z)
            assert (z-2)*p*p + 4 == (z+2)*q*q
            r = 9*t*p - 6
            assert r % 648 == 471 and r*t > 0
            assert r**3 - 1728 == (r-12)*27*(3*t*t+4)*q*q
            assert (r**3 - 1728) % (3**7) == 2*3**6
            assert gcd(3*t*t+4, r-12) == 1
            count += 1
    print(f"{count} polynomial specializations verified")


if __name__ == "__main__":
    for r in (23, -25, -177, 471):
        d, _ = sf(r**3 - 1728)
        check_model(r, 1, (d+1)//2, 1, (d-1)//2)
    check_model(23, 1609, 432, 5, 17321)
    check_model(-25, 1009, 12, 5, 761)
    check_model(-177, 673, 36, 23, 2213)
    check_model(471, 433, 216, 11, 1691)
    check_polynomials()
