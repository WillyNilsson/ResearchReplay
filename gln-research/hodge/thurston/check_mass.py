"""Sample calculations for the Thurston ball. Python 3.10+, standard library."""
from cmath import phase
from itertools import combinations
from math import exp, isclose, isqrt, pi, sqrt

P = 1_000_003
assert all(P % k for k in range(2, isqrt(P) + 1))


def square_row(a):
    return [x*y % P for i, x in enumerate(a) for y in a[i:]]


def select(rows):
    """Row indices giving independent quadratic evaluations modulo P."""
    pivots = {}
    out = []
    for i, a in enumerate(rows):
        v = square_row(a)
        for j in sorted(pivots):
            if v[j]:
                v = [(x-v[j]*y) % P for x, y in zip(v, pivots[j])]
        if any(v):
            j = next(j for j, x in enumerate(v) if x)
            inv = pow(v[j], -1, P)
            pivots[j] = [(x*inv) % P for x in v]
            out.append(i)
    return out


def chart(w):
    f = w[0]**2 - sum(x*x for x in w[1:])
    a = (1-f, 2*w[0], 1+f, *(2*x for x in w[1:]))
    assert a[0]**2 + a[1]**2 == sum(x*x for x in a[2:]) > 0
    return a


def rational(n):
    def dot(u, v):
        return sum(x*y*(1 if i < 2 else -1)
                   for i, (x, y) in enumerate(zip(u, v)))

    def projected(u):
        # Remove the hyperbolic plane on coordinates 0,2.
        return u[1]**2 - sum(x*x for x in u[3:])

    def add(u, v, t):
        return tuple(x+t*y for x, y in zip(u, v))

    def third(v, w, t):
        # Null combination of b, v and w. Avoid the pole in this chart.
        c = add(v, w, t)
        h = dot(b, c)
        assert h
        return tuple(h*x-t*dot(v, w)*y for x, y in zip(c, b))

    z = (0,)*(n-1)
    b = (1, 0, 1, *z)
    c = (1, 0, -1, *z)
    basis = [(0, 1, 1, *z)]
    for i in range(n-1):
        yz = tuple(4*int(i == j) for j in range(n-1))
        basis.append((0, 5, 3, *yz))
    assert all(projected(v) > 0 for v in basis)

    grid = [b, c]+basis
    for v in basis:
        conic = [b, c, v]+[third(c, v, t) for t in range(3, 7)]
        assert len(select(conic)) == 5
        grid.extend(conic[3:])
    for v, w in combinations(basis, 2):
        a = third(v, w, 1)
        assert projected(a) > 0
        grid.append(a)
    k = (n+2)*(n+3)//2 - 1
    assert len(grid) == k+2*n
    assert all(any(v) and not dot(v, v) for v in grid)
    assert len(select(grid)) == k
    print("Rational null cone, n =", n, "sites", len(grid), "quadratic rank", k)


def pairing(a, b):
    # A2 plus A2(-6), or the rank-three restriction.
    def a2(e, f, u, v):
        return 2*e*u + 2*f*v - e*v - f*u
    r = a2(*a[:2], *b[:2])
    if len(a) == 3:
        return r - 12*a[2]*b[2]
    return r - 6*a2(*a[2:], *b[2:])


def anisotropic(n):
    b = (1, 0) + (0,)*n
    cs = [(0, 0) + tuple(int(i == j) for j in range(n)) for i in range(n)]
    cs.append((1, 2, 1) + (0,)*(n-1))
    transforms = []
    for c in cs:
        d = -pairing(c, c)//2
        assert pairing(c, b) == 0 and d in (3, 6)
        r, s = (2, 1) if d == 3 else (5, 2)
        assert r*r-d*s*s == 1
        # A power congruent to identity modulo 2d suffices on this lattice.
        a, t = r, s
        while (a-1) % (2*d) or t % (2*d):
            a, t = a*r+d*s*t, a*s+r*t
        assert a*a-d*t*t == 1

        def step(u, a=a, t=t, c=c, d=d):
            dx = (a-1)//2*pairing(b, u) - t//2*pairing(c, u)
            dy = t//2*pairing(b, u) - (a-1)//(2*d)*pairing(c, u)
            v = tuple(x+dx*y+dy*z for x, y, z in zip(u, b, c))
            assert pairing(v, v) == pairing(u, u)
            return v

        transforms.append(step)

    basis = [b] + [step(b) for step in transforms]
    rows = list(basis)
    for u, v in combinations(basis, 2):
        p = pairing(u, v)
        assert abs(p) > 2
        # The two extra sites here are integral reflections, as m = 2.
        u1 = tuple(x-p*y for x, y in zip(u, v))
        v1 = tuple(y-p*x for x, y in zip(u, v))
        assert len(select([u, v, u1, v1])) == 3
        rows.extend([u1, v1])
    assert len(rows) == (n+2)**2
    assert all(pairing(x, x) == 2 for x in rows)
    rank = len(select(rows))
    assert rank == (n+2)*(n+3)//2
    print("Anisotropic cubic, n =", n, "sites", len(rows), "quadratic rank", rank)


def arc_integral(a, b, t):
    """Integral of exp(-t*x/pi) sin x on [a,b]."""
    from math import cos, sin
    c = -t/pi

    def primitive(x):
        return exp(c*x)*(c*sin(x)-cos(x))/(1+c*c)

    return primitive(b)-primitive(a)


def weighted():
    # Compare integral and phase formulas for one universal vector at a time.
    # Here S is diagonal, C is a single column. Both lower-rank strata occur.
    from math import floor
    sr = sqrt(0.5)
    models = [(sr, sr, 0, 0), (0.8, 0.6, 0.48, 0.12),
              (sr, sr, -sr, 0), (1, 0, -1, 0), (1, 0, 0, 0)]
    count, zero = 0, 0
    for s, t, u, v in models:
        assert isclose(s*s+t*t, 1)
        assert s*s >= u*u and t*t >= v*v
        assert (s*s-u*u)*(t*t-v*v) >= (u*v)**2
        for k in range(-3, 4):
            x1, x2, y = chart((k,))
            X = complex(x1, x2)
            z = complex(s*x1+u*y, t*x2+v*y)
            if not z:
                zero += 1
                continue
            assert -pi < phase(z/X) < pi
            phi = (phase(X)+phase(z/X))/pi
            for log_q in (-2.0, -0.5, 0, 0.75, 2.0):
                # Integrate each constant-floor piece separately.
                j = floor(phi)
                numerator = 0.0
                for level in range(j, j+3):
                    a = max(0.0, pi*(phi-level))
                    b = min(pi, pi*(phi+2-level))
                    if b <= a:
                        continue
                    numerator += (exp(log_q*level)*abs(z)
                                  * exp(-log_q*(level-phi))
                                  * arc_integral(a, b, log_q))
                ans = numerator/(2*arc_integral(0, pi, log_q))
                assert isclose(ans, abs(z)*exp(log_q*phi), rel_tol=2e-12)
                count += 1
    assert zero == 4
    print(count, "weighted integrals and", zero, "vanishing sites.")


if __name__ == "__main__":
    assert len(select((1, u) for u in range(3))) == 3
    for n in range(1, 5):
        rational(n)
    for n in (1, 2):
        anisotropic(n)
    weighted()
