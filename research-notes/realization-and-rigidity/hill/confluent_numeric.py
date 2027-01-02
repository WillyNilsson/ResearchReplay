"""Independent Fourier estimates for the confluent critical value formula.

Use the tridiagonal Fourier recurrence in the mass gauge, without any
canonical solution or conic calculation. Requires mpmath. The output
consists of point estimates with a truncation comparison.
"""
import mpmath as mp
mp.mp.dps = 245
half = mp.mpf("0.5")
t = mp.mpf(1)


def critical_ratio(N, above, below, depth):
    rs = [mp.mpf(v) for v in above+below]
    plus = [mp.mpf(v)-half for v in above]
    minus = [mp.mpf(v)-half for v in below]
    k = len(rs)
    factors = [mp.cospi(r-half*N) for r in rs]
    s = factors.count(0)
    assert s in (0, 1)
    rho = mp.exp(4-k)*t/(2**k*N**(4-k))
    if s:
        prediction = (mp.power(2, k-2)*mp.fprod(v for v in factors if v))**2*rho**(2*N)
    else:
        prediction = 2**k*mp.fprod(factors)*rho**N
    scale = mp.sqrt(-prediction)/(2*mp.pi)
    nu = half*N
    lo = -nu-depth
    # In the mass gauge p^2 = -u+offset.
    offset = mp.mpf(0)
    if k == 3:
        offset = -t*(sum(minus)+plus[0]+half)/2-t*t/32
    elif k == 2:
        offset = -t/2

    def determinant(u, delta):
        f, old, fu, oldu = mp.mpf(1), mp.mpf(0), mp.mpf(0), mp.mpf(0)
        norm = 1
        for position in range(N+2*depth+1):
            j = lo+position
            v = j+delta
            diag = -v*v-u
            if len(minus) == 2:
                diag += t*(v-plus[0]) if plus else -t
            up = mp.fprod(v-1-m for m in plus)*(-1)**len(plus)
            down = mp.fprod(v+m for m in minus)
            link = t*up*down
            newnorm = nu*nu-j*j if abs(j) != nu else 1
            g = (diag*f-link*old/norm)/newnorm
            gu = (-f+diag*fu-link*oldu/norm)/newnorm
            f, old, fu, oldu = g, f, gu, fu
            norm = newnorm
        return f, fu

    initial = offset-nu*nu
    center = mp.findroot(lambda x: determinant(x, 0)[1],
                         (initial, initial+mp.mpf("0.04")))
    def system(u, v):
        f, fu = determinant(u, scale*v)
        return f/prediction, fu
    u, v = mp.findroot(system, (center, 1), tol=mp.mpf("1e-50"),
                       verify=False, maxsteps=12)
    residual = max(map(abs, system(u, v)))
    assert residual < mp.mpf("1e-30"), (N, k, s, residual)
    return -4*mp.sinpi(scale*v)**2/prediction


def main():
    global t
    cases = [
        ("I-3", ["0.27"], ["0.36", "-0.29"]),
        ("I-3", ["0.27"], ["0", "-0.29"]),
        ("I-3", ["0"], ["0.36", "-0.29"]),
        ("I-2", [], ["0.36", "-0.29"]),
        ("I-2", [], ["0", "-0.29"]),
        ("II-2", ["0.36"], ["-0.29"]),
        ("II-2", ["0"], ["-0.29"]),
        ("II-1", ["0.36"], []),
        ("II-1", ["0"], []),
        ("II-0", [], []),
    ]
    print("Odd N = 7, 13, 19 with t = 1")
    for name, above, below in cases:
        row = []
        change = mp.mpf(0)
        for N in (7, 13, 19):
            v0 = critical_ratio(N, above, below, 58)
            v1 = critical_ratio(N, above, below, 74)
            step = abs(v1-v0)
            assert step < mp.mpf("1e-10"), (name, N, step)
            change = max(change, step)
            row.append(mp.nstr(mp.chop(v1, tol=mp.mpf("1e-15")), 11))
        print(name, "r =", ",".join(below+above if name.startswith("I-") else above+below) or "empty",
              "ratios", *row, "change", mp.nstr(change, 3))

    t = mp.mpc("0.6", "0.8")
    print("Even N = 16 with t = 0.6 + 0.8i")
    for name, above, below in cases:
        above = ["0.5" if v == "0" else v for v in above]
        below = ["0.5" if v == "0" else v for v in below]
        v0 = critical_ratio(16, above, below, 58)
        v1 = critical_ratio(16, above, below, 74)
        change = abs(v1-v0)
        assert change < mp.mpf("1e-10"), (name, change)
        print(name, "r =", ",".join(below+above if name.startswith("I-") else above+below) or "empty",
              "ratio", mp.nstr(v1, 10), "change", mp.nstr(change, 3))


if __name__ == "__main__":
    main()
