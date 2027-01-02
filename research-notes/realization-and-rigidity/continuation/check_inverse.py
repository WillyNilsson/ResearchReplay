"""Finite checks for Alternating monodromy and the inverse Floquet problem.

Python 3 and mpmath 1.3.0. No interval arithmetic. The estimates in
the proof are independent of these point calculations.
"""
from itertools import permutations
from math import gcd
from mpmath import mp

mp.dps = 90
pi, i = mp.pi, mp.j


def group_checks():
    count = 0
    for m in range(2, 8):
        for g in permutations(range(m)):
            f = {a: b for a, b in enumerate(g) if a != b}
            if not f:
                continue
            d = max(f) - min(f)
            h = {a + d: b + d for a, b in f.items()}
            products = [{b: a for a, b in u.items()} for u in (h, f)] + [h, f]
            moved = []
            for n in range(m + d):
                y = n
                for perm in products:
                    y = perm.get(y, y)
                if y != n:
                    moved.append(n)
            assert len(moved) == 3
            count += 1
    print("Nonidentity permutations, diametral commutator test:", count)

    count = 0
    for d in range(1, 81):
        for r in range(d):
            pivots = {}
            for j in range(d):
                row = (1 << j) ^ (1 << ((j + r) % d))
                while row:
                    p = row.bit_length() - 1
                    if p in pivots:
                        row ^= pivots[p]
                    else:
                        pivots[p] = row
                        break
            assert len(pivots) == d - gcd(d, r)
            count += 1
    print("Binary rank tests:", count)


def coords(n, v):
    return 2*n + mp.mpf('0.5') + i*mp.log(8*pi*n)/pi + v


def theta(x, tau, order):
    """Theta_3 with x of period one."""
    return pi**order * mp.jtheta(3, pi*x, mp.exp(i*pi*tau), order)


def p_value_and_slope(x, tau):
    """p_tau(h+x) + pi*i, and the derivative in x."""
    a, b, c = [theta(x, tau, k) for k in range(3)]
    p = b/a
    return p, c/a - p*p


def double(n):
    def residual(v):
        z = coords(n, v)
        return 4*n*(theta(0, z, 2)/(4*pi*i*theta(0, z, 0)) + 1/(2*z))

    v = mp.findroot(residual, 0)
    assert abs(v) < mp.mpf('0.25')
    tau = -1/coords(n, v)
    assert abs(p_value_and_slope(0, tau)[1]) < mp.mpf('1e-68')
    print("Double stationary point, N =", n, "tau =", mp.nstr(tau, 27))


def prescribed(n, r, d):
    target = pi*i*r/d

    def residual(v, t):
        z = coords(n, v)
        f, df = p_value_and_slope(t/(2*pi), z)
        return i*t+z*f-target, i+z*df/(2*pi)

    t0 = mp.findroot(lambda x: x - mp.tan(x) - pi*r/d,
                     (-pi/2+mp.mpf('.00001'), 0), solver='bisect', maxsteps=340)
    v0 = mp.log(1/mp.cos(t0))/(pi*i)
    v, t = mp.findroot(residual, (v0, t0))
    z = coords(n, v)
    tau, x = -1/z, t/(2*pi*z)
    # Check independently using the original nome near the unit circle.
    p, dp = p_value_and_slope(x, tau)
    p2, dp2 = p_value_and_slope(-x, tau)
    assert max(abs(p-target), abs(p2+target), abs(dp), abs(dp2)) < mp.mpf('1e-68')
    assert abs(mp.diff(lambda y: p_value_and_slope(y, tau)[1], x)) > 1
    print("r/D =", str(r)+"/"+str(d), "N =", n)
    print("  tau =", mp.nstr(tau, 27))
    print("  x   =", mp.nstr(x, 27))


if __name__ == "__main__":
    group_checks()
    for N in [32, 64, 128]:
        double(N)
    for r, D in [(1, 1), (1, 2), (2, 6), (1, 11)]:
        prescribed(32, r, D)
    print("All indicated value and slope residuals below 1e-68 (point estimates).")
