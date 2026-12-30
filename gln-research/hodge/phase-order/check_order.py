"""Exact finite tests for order.tex. Requires only Python 3."""
from fractions import Fraction as Q
from math import comb, factorial, prod
from random import Random


def interpolation(n, t):
    # The exterior Euler resolution gives
    # ch(B_i) = sum_{j=0}^i (-1)^j binom(n+1,i-j) exp((j+1)H).
    weights = [
        Q((-1) ** i, factorial(n)) * prod(t + a for a in range(-i, n-i))
        for i in range(n+1)
    ]
    assert min(weights) >= 0
    if 0 < t < 1:
        assert min(weights) > 0
    for degree in range(n+1):
        scaled = [
            sum((-1) ** j * comb(n+1, i-j) * (j+1) ** degree
                for j in range(i+1))
            for i in range(n+1)
        ]
        assert sum(w * v for w, v in zip(weights, scaled)) == t ** degree


def dot(a, b):
    return a[0]*b[0] - sum(x*y for x, y in zip(a[1:], b[1:]))


def test_surface(rng):
    def timelike(extra):
        a, b = [rng.randint(-5, 5) for _ in range(2)]
        return abs(a) + abs(b) + extra, a, b

    H, D = timelike(1), timelike(rng.randint(0, 3))
    h, H2 = dot(H, D), dot(H, H)
    C = [rng.randint(-12, 12) for _ in H]
    y = dot(H, C)
    if not y:
        C[0] += 1
        y = dot(H, C)
    r = rng.choice((-7, -2, -1, 1, 3, 5))
    z = Q(dot(C, C) - rng.randint(0, 7), 2*r)
    assert 2 * y * dot(D, C) >= h * dot(C, C)
    assert y * dot(D, C) >= h * r * z
    assert y*y >= 2 * H2 * r * z
    s, v = [Q(rng.randint(-6, 6), 5) for _ in range(2)]
    u, nu = Q(r, y), (z - s*r)/y
    W = Q(dot(D, C), y) - h * nu * u
    # B(t)=B+tD, s(t)=s+vt. Differentiate the quotient directly.
    slope_dot = ((-dot(D, C) - v*r)*y + (z-s*r)*h*r)/(y*y)
    assert slope_dot == -W - v*u
    assert W - h*s*u*u == (y * dot(D, C) - h*r*z)/(y*y)
    # A numerical wall with three factors of common slope, not an
    # assertion of existence of any object.
    y_i = [rng.randint(1, 9) for _ in range(3)]
    r_i = [rng.randint(-4, 4) for _ in y_i]
    dc_i = [rng.randint(-10, 10) for _ in y_i]
    z_i = [nu*b+s*a for a, b in zip(r_i, y_i)]
    Y, R = sum(y_i), sum(r_i)
    averaged = sum((b*c-h*a*d)/b for a, b, c, d in zip(r_i, y_i, dc_i, z_i))/Y
    variance = sum(b*(Q(a, b)-Q(R, Y))**2 for a, b in zip(r_i, y_i))/Y
    assert (Y*sum(dc_i)-h*R*sum(z_i))/(Y*Y) == averaged + h*s*variance


if __name__ == "__main__":
    ts = sorted({Q(i, j) for j in range(1, 12) for i in range(j+1)})
    for n in range(16):
        for t in ts:
            interpolation(n, t)
    print("Interpolation and signs checked on", 16*len(ts), "pairs.")
    random = Random(2311)
    for _ in range(6000):
        test_surface(random)
    print("6000 exact intersection, derivative and averaging checks passed.")
