"""Exact finite-field certificate for the degree-eleven specialization.

Python 3.9+ standard library. Run with normal assertions enabled.
All coefficient lists for characteristic polynomials are in descending order.
"""
from array import array

P = 23
D = 11
A = 9


def trace_counts(n):
    """Count chi(Norm(x^11-11*x+9)) in F_(23^n), including infinity.

    The first 11 entries give frequencies of zeta^j, the last counts zeros.
    Elements are encoded by the base-23 digits of their polynomial basis.
    """
    q = P**n
    exps = array("I", [0]) * (q - 1)
    logs = bytearray([255]) * q
    x = 1
    # For n>1 the generator g satisfies g^n+u*g+v=0. Its norm is 5.
    u = 2 if n in (2, 3) else 3
    v = (-1)**n * 5 % P
    for j in range(q - 1):
        assert x and logs[x] == 255  # all nonzero elements are units
        exps[j] = x
        logs[x] = j % D
        if n == 1:
            x = x * 5 % P
        else:
            top, rest = divmod(x, q // P)
            x = P * (rest - rest % P + (rest % P - top * u) % P) + (-top * v) % P
    assert x == 1 and exps[(q - 1) // (P - 1) % (q - 1)] == 5
    logs[0] = D
    counts = [0] * (D + 1)
    counts[0] = 1  # infinity
    counts[logs[A]] += 1  # x=0
    for j, x in enumerate(exps):
        y = exps[D * j % (q - 1)]
        # Evaluate y - 11*x + 9 coefficient by coefficient.
        f = (y % P - D * (x % P) + A) % P
        scale = P
        for _ in range(1, n):
            x //= P
            y //= P
            f += scale * ((y % P - D * (x % P)) % P)
            scale *= P
        counts[logs[f]] += 1
    assert sum(counts) == q + 1
    return counts


def coefficients(histograms, prime, zeta):
    """Compute c_0 through c_5 from n*c_n=sum_{i=1}^n S_i*c_{n-i}."""
    assert zeta != 1 and pow(zeta, D, prime) == 1
    sums = [sum(count * pow(zeta, j, prime) for j, count in enumerate(row[:D]))
            % prime for row in histograms]
    c = [1]
    for n in range(1, len(sums) + 1):
        val = sum(sums[i-1] * c[n-i] for i in range(1, n+1))
        c.append(val * pow(n, -1, prime) % prime)
    return c


def trim(a, prime):
    a = [i % prime for i in a]
    while a and not a[-1]:
        a.pop()
    return a


def remainder(a, b, prime):
    # For these polynomial operations only, coefficients are in ascending order.
    a = trim(a, prime)
    while len(a) >= len(b):
        shift = len(a) - len(b)
        s = a[-1] * pow(b[-1], -1, prime) % prime
        for j, x in enumerate(b):
            a[j + shift] -= s * x
        a = trim(a, prime)
    return a


def multiply(a, b, f, prime):
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] += x * y
    return remainder(c, f, prime)


def power_of_x(k, f, prime):
    a, b = [0, 1], [1]
    while k:
        if k % 2:
            b = multiply(b, a, f, prime)
        a = multiply(a, a, f, prime)
        k //= 2
    return b


def check():
    if not __debug__:
        raise RuntimeError("Run without Python optimization flags.")
    # f and f' have no common root since 9^10 != 10^10 modulo 23.
    assert pow(A, 10, P) != pow(10, 10, P)
    rows = []
    for n in range(1, 6):
        rows.append(trace_counts(n))
        print("n =", n, "counts including infinity and zeros =", rows[-1], flush=True)

    q, zeta = 89, 8
    c = coefficients(rows, q, zeta)
    bar = coefficients(rows, q, pow(zeta, -1, q))
    det_signed = c[5] * P**4 * pow(bar[4], -1, q) % q
    c += [det_signed * pow(P, -j, q) * bar[j] % q for j in range(3,-1,-1)]
    assert c == [1, 33, 78, 25, 47, 51, 54, 58, 36, 79]
    print("chi polynomial at (89, zeta-8) =", c)
    print("conjugate c_4 at that place =", bar[4])

    f = c[::-1]
    r3 = power_of_x(q**3, f, q)
    print("X^(89^3) mod polynomial, ascending =", r3)
    a, b = f, r3.copy() + [0, 0]
    b[1] -= 1
    b = trim(b, q)
    while b:
        a, b = b, remainder(a, b, q)
    assert len(a) == 1
    assert power_of_x(q**9, f, q) == [0, 1]
    print("gcd with X^(89^3)-X is 1 and X^(89^9) reduces to X.")

    first = [coefficients(rows[:1], P, z)[1] for z in (3, pow(3,-1,P))]
    assert first == [2, 6]
    print("c_1 and conjugate c_1 at (23, zeta-3) =", first)
    print("Finite-field arithmetic verified. The Hodge-theoretic implication uses the written proof.")


if __name__ == "__main__":
    check()
