"""Exact finite checks for Continuation of Heun accessory parameters.

Only the Python standard library is needed. The program checks algebra,
local recurrences and finite Taylor coefficients. It cannot certify analytic
continuation, trace estimates or the classification of an infinite group.
"""
from fractions import Fraction as F
from itertools import product
from math import factorial, prod
from random import Random


def conic_checks():
    rng = Random(260724920)
    for count in range(500):
        a, b, d0, d1 = (F(rng.randint(-6, 6), 5) for _ in range(4))
        eps = (-1)**count
        if count % 3:
            a = -eps*b
        P, Q, H = a*b+d0*d1, a*d0+b*d1, a*d1+b*d0
        D = a*a+b*b+d0*d0+d1*d1+a*b*d0*d1
        L, M = Q+eps*H, D+2*eps*P-H*H/4
        assert L == (a+eps*b)*(d0+eps*d1)
        if a == -eps*b:
            assert M == (1-b*b/4)*(d0+eps*d1)**2
        B = F(rng.randint(2, 20))
        U = F(rng.randint(1, 25), 6)
        y = B+1/B
        J = y*y-4
        x0, z0 = (2*P+y*H)/J, (y*P+2*H)/J
        G = 1+(Q*y+D)/J+(P*P+H*H+y*P*H)/J**2
        x, z = x0+U+G/U, z0+B*U+G/(B*U)
        assert x*x+y*y+z*z-x*y*z+P*x+Q*y+H*z+D-4 == 0
        assert (z-z0-(x-x0)/B)/(B-1/B) == U
        assert (G-(1-eps*x0/2)**2)*J == L*y+M
    print("Fricke conic and cancellation identities pass at 500 rational inputs.")


def reciprocal(f):
    """Truncated series of 1/f with the same length as f."""
    g = [1/F(f[0])]
    for k in range(1, len(f)):
        g.append(-sum(f[i]*g[k-i] for i in range(1, k+1))*g[0])
    return g


def diagonal_root(N, sign, masses, top):
    """Root series of a diagonal in the exact Schur complement at delta=0.

    A mass of None indicates the decoupling in Section 5. A continued
    fraction of depth h suffices at Taylor order h, since each step
    contributes another power of t. The opposite endpoint is excluded.
    """
    retained = [v for v in masses if v is not None]
    lost = [i for i, v in enumerate(masses) if v is None]
    regular = int(not lost)
    coefficient = (sum(masses[:2])-sum(masses[2:]) if regular else
                   (1 if lost[0] < 2 else -1)*int(len(lost) == 1))
    constant = sum(prod(masses[i] for i in group if masses[i] is not None)
                   for group in ((0, 1), (2, 3)) if set(lost) <= set(group))

    def link(j):
        return (prod(j-v if v is not None else -1 for v in masses[:2]) *
                prod(j+1+v if v is not None else 1 for v in masses[2:]))

    start = F(sign*N, 2)
    u = [-start**2] + [F(0)]*top
    for degree in range(1, top+1):
        def diag(j, order):
            a = [-v for v in u[:order+1]]
            a[0] -= j*j
            if order:
                a[1] += -regular*j*j+coefficient*j-constant
                for index in range(1, order+1):
                    a[index] += regular*u[index-1]
            return a

        residual = diag(start, degree)[degree]
        for step in (1, -1):
            depth = min(N-1, degree) if step == -sign else degree
            inv = []
            for distance in range(depth, 0, -1):
                j = start+step*distance
                denominator = diag(j, degree-distance)
                factor = link(min(j, j+step))
                for i, value in enumerate(inv):
                    denominator[i+1] -= factor*value
                inv = reciprocal(denominator)
            if inv:
                residual -= link(min(start, start+step))*inv[-1]
        u[degree] = residual
    return u


def schur_checks():
    counts = [0]*5
    for N in range(1, 7):
        nu = F(N, 2)
        for upper, lower in product(range(3), repeat=2):
            retained = list(range(upper))+list(range(2, 2+lower))
            # The roots are nested separately for odd and even N.
            for zero_set in ([], retained[:1], retained[-1:], retained, [0, 2]):
                if not set(zero_set) <= set(retained):
                    continue
                masses = [None]*4
                for i in retained:
                    masses[i] = -nu+(i % N) if i in zero_set else F(1+i, 7)
                factors = [(masses[i]+k-nu, -1 if i < 2 else 1)
                           for i in retained for k in range(1, N+1)]
                s = sum(x == 0 for x, _ in factors)
                assert s == len(zero_set)
                counts[s] += 1
                top = N+2 if s >= 2 else N
                minus = diagonal_root(N, -1, masses, top)
                plus = diagonal_root(N, 1, masses, top)
                diff = [y-x for x, y in zip(minus, plus)]
                assert not any(diff[:N]), (N, masses, diff)
                if s == 1:
                    derivative = prod(x or slope for x, slope in factors)
                    expected = F(derivative)/(N*factorial(N-1)**4)
                    assert diff[N] == expected, (N, masses, diff, expected)
                if s >= 2:
                    assert not any(diff), (N, masses, diff)
    print("Schur series pass for N = 1 through 6 in all nine decouplings.")
    print("Counts for s = 0, 1, 2, 3, 4 are", *counts)


def cusp_checks():
    # In the scaled local variable v=pi*(xi-h_j), the cusp coefficient
    # after adding the energy E is
    # lambda+(d^2-1/4)csc^2(v)+(e^2-1/4)sec^2(v), lambda=4u.
    # Compute v^2 csc^2(v) and sec^2(v) by series inversion.
    limit = 10
    csc = reciprocal([F((-1)**k*2**(2*k+1), factorial(2*k+2))
                      for k in range(limit+1)])
    sec = reciprocal([F(1)]+[F((-1)**k*2**(2*k-1), factorial(2*k))
                              for k in range(1, limit+1)])
    tests = 0
    for d, e in product(range(1, limit+1), range(limit+1)):
        potential = [(d*d-F(1, 4))*csc[i+1]+(e*e-F(1, 4))*sec[i]
                     for i in range(d)]
        scale = prod(4*n*(n-d) for n in range(1, d))
        # Both expressions have degree at most d in lambda.
        for value in range(1, d+2):
            f = [F(1)]
            for n in range(1, d+1):
                residual = value*f[n-1]+sum(
                    potential[i]*f[n-1-i] for i in range(n))
                if n != d:
                    f.append(residual/(4*n*(n-d)))
            expected = prod(value+(1-d+e+2*k)**2 for k in range(d))
            assert scale*residual == expected
        tests += 1
    print("Cusp Frobenius products pass by exact interpolation for",
          tests, "pairs of degrees, up to 10.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so that all assertions are active.")
    conic_checks()
    schur_checks()
    cusp_checks()
