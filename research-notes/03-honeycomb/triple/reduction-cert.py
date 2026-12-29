
"""Exact period-four scalar calculation in the reduction of nested strip bridges.
Run with Python 3 and SymPy. No strip enumeration or floating point calculations.
"""
from functools import lru_cache
from sympy.polys.domains import QQ

K = QQ.cyclotomic_field(16)
Q = K.unit
q, i, z, k = Q**2, Q**4, Q**3, Q**6
zero = K.zero
one = K.one


def bar(x):
    return sum(c * Q**(-r) for r, c in enumerate(reversed(x.to_list())))


def factorial(n, base):
    assert 0 <= n <= 4
    x = one
    for m in range(1, n+1):
        x *= sum(base**j for j in range(m))
    return x


def e(s):
    return {-1: z**-1, 0: one, 1: zero}[s]


def f(s):
    return {-1: zero, 0: one, 1: z}[s]


@lru_cache(None)
def steps(sign, s, n, h):
    """Undivided a-step part in (15) and (23), retaining h tail charges."""
    if abs(s) > 1 or h < 0 or h > n:
        return zero
    if n == 0:
        return one
    if sign == 1:
        x = one if s == 0 else -i*z
        u = q * i**(-s) * x * steps(sign, s+1, n-1, h)
        v = q * (i**-1-i) * f(s) * i**(-2*(n-1))
        return u + v * steps(sign, s-1, n-1, h-1)
    x = one if s == 0 else -i**-1/z
    u = x * steps(sign, s-1, n-1, h)
    v = (i-i**-1) * i**s * e(s)
    return u + v * steps(sign, s+1, n-1, h-1)


def rising(n, p):
    """D_n through a=M_{0,-}. Output w, #H, tail index and coefficient."""
    for b in range(3):
        v = -1 + b
        epart = [one, e(-1), e(-1)*e(0)][b]/factorial(b, k**-1)
        for h in range(2):
            for w in (-1, 0, 1):
                a = w-v+2*h
                r = n-a-b
                if a < 0 or r < 0:
                    continue
                ypart = steps(1, v, a, h)/factorial(a, k**-1)
                yield w, h, r, epart*ypart*i**(-a*(p+r))*k**(v*r)


def falling(n, s, tau):
    """Combined decreasing transfer through the single input s."""
    for v in (-1, 0, 1):
        for h in range(2):
            a = s-v+2*h
            if a < 0:
                continue
            xpart = (-tau)**a * steps(-1, s, a, h)/factorial(a, k)
            for w in range(-1, v+1):
                b = v-w
                r = n-a-b
                if r < 0:
                    continue
                fpart = one
                for l in range(w+1, v+1):
                    fpart *= f(l)
                fpart /= factorial(b, k)
                yield w, h, r, xpart*fpart*k**(w*(r-1))


def matrix(sign, j, deficit, expected):
    M = [[zero, zero], [zero, zero]]

    def add(w, r, ell, coeff):
        if not coeff or w != expected:
            return
        assert r == 2*(j-1)-2*ell+int(sign == 1)-deficit+1-sign*w
        M[h][ell] += coeff

    for h in range(2):
        n = 2*j-2*h+int(sign == 1)-deficit
        if n < 0:
            continue
        if sign == 1:
            for w, ell, r, c in rising(n, 1-j):
                if not h:
                    add(w, r, ell, c)
                else:
                    if ell == 0:
                        add(w, r, 1, i**w*c)
                    if w == -1:
                        add(1, r, ell, c)
        else:
            tau = -k**(2*(j-2*h)-n-3)
            for w, ell, r, c in falling(n, 1, tau):
                if h+ell <= 1:
                    add(w, r, h+ell, i**h*c)
            if h:
                for w, ell, r, c in falling(n, -1, tau):
                    add(w, r, ell, c)
    return M


def product(M, x):
    return tuple(a*x[0] + b*x[1] for a, b in M)


def calc(sign):
    # Three vectors for each j. The second and third contain the coefficients
    # of the two one-vacancy words, after using A L=L and A L_+=L_+-B L.
    V = [((one+q, zero), (one, zero), (zero, zero)) if sign == 1
         else ((one/(z*(1-k**-1)), zero), (zero, zero), (zero, zero))]
    for j in range(1, 7):
        U, A, B = V[-1]
        M = matrix(sign, j, 0, sign)
        N = matrix(sign, j, 1, sign)
        P = matrix(sign, j, 1, 0)
        u = product(M, U)
        a = product(N, A)
        b = product(P, U)
        if j == 1:
            if sign == 1:
                b = tuple(y-x for x, y in zip(a, b))
            else:
                assert a == (zero, zero)
                a, b = b, a
        else:
            assert product(N, B) == (zero, zero)
        V.append((u, a, b))
    return V


up, down = calc(1), calc(-1)
factor = up[5][1][1]
assert factor and up[1][1][1] == one
for sign, V, rho in [(1, up, factor), (-1, down, bar(factor))]:
    base = 1 if sign == 1 else 2
    for before, after in zip(V[base], V[base+4]):
        assert tuple(rho*x for x in before) == after
    # At larger j only the output indices and the phases modulo four matter.
    for j in range(base+1, base+5):
        for d, w in [(0, sign), (1, sign), (1, 0)]:
            assert matrix(sign, j, d, w) == matrix(sign, j+4, d, w)
for j in range(1, 5):
    u = up[j][1][1]
    d = down[j+1][1][1]
    assert u and u + up[j][2][1] == zero
    assert d and d + down[j+1][2][1] == zero
    assert -i*k**(4*j-6)*d == bar(u)
print("Verified both recurrences, the nonzero conjugate scales and the four-step cycles.")
