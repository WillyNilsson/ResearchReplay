"""Whole-chain distance test for Tensor spectral prices on every CAT(0) plane.

Uses mpmath (tested with 1.3.0). Newton optimization in high precision,
then independent interval evaluation of a convex lower and upper bound.
Reproduction aid. The paper's geometric proofs do not use this script.
"""
from mpmath import mp, iv

mp.dps, iv.dps = 76, 62


def evaluate(t, u, width, v, ctx=mp, hessian=False):
    """Eliminate all the zero-height intermediates by reflection."""
    n = len(v)
    half = width/(2*n)
    x = [t] + v + [u]
    z = [0] + [half*ctx.cosh(a) if ctx is mp else
               half*(ctx.exp(a)+ctx.exp(-a))/2 for a in v] + [0]
    dz = [0] + [half*ctx.sinh(a) if ctx is mp else
                half*(ctx.exp(a)-ctx.exp(-a))/2 for a in v] + [0]
    total = 0
    grad = [0]*(n+2)
    diag, upper = [0]*(n+2), [0]*(n+1)
    for k in range(n+1):
        l = k+1
        dx, height = x[l]-x[k], z[k]+z[l]
        r = ctx.sqrt(dx*dx+height*height)
        total += r
        grad[k] += (-dx+height*dz[k])/r
        grad[l] += (dx+height*dz[l])/r
        if hessian:
            # Hessian of a Euclidean norm of a 2-vector, plus inner second derivatives
            p, q = -height-dx*dz[k], height-dx*dz[l]
            diag[k] += p*p/(r**3) + height*z[k]/r
            diag[l] += q*q/(r**3) + height*z[l]/r
            upper[k] += p*q/(r**3)
    return total, grad[1:-1], diag[1:-1], upper[1:-1]


def solve_tridiagonal(diag, upper, rhs):
    n = len(rhs)
    for j in range(1, n):
        scale = upper[j-1]/diag[j-1]
        rhs[j] -= scale*rhs[j-1]
        diag[j] -= scale*upper[j-1]
    rhs[-1] /= diag[-1]
    for j in reversed(range(n-1)):
        rhs[j] = (rhs[j]-upper[j]*rhs[j+1])/diag[j]
    return rhs


def optimize(t, u, width, n):
    def guess(x):
        return mp.atanh((mp.sinh(width-x)*mp.tanh(t)
                         + mp.sinh(x)*mp.tanh(u))/mp.sinh(width))
    v = [guess(width*(2*j+1)/(2*n)) for j in range(n)]
    for _ in range(24):
        val, grad, diag, upper = evaluate(t, u, width, v, hessian=True)
        if max(map(abs, grad)) < mp.mpf('1e-51'):
            return v
        v = [a-b for a, b in zip(v, solve_tridiagonal(diag, upper, grad))]
    raise ArithmeticError("Newton step failed to reach tolerance")


def test(t0, u0, width0, n):
    t, u, width = map(mp.mpf, [t0, u0, width0])
    d = mp.acosh(mp.cosh(t)*mp.cosh(u)*mp.cosh(width)-mp.sinh(t)*mp.sinh(u))
    v = optimize(t, u, width, n)
    length = evaluate(t, u, width, v)[0]
    # The true minimizer is in the box [-B,B]^n by coordinatewise clipping.
    # Decimal inputs and a rounded trial vector give reproducible intervals.
    B = max(abs(t), abs(u))
    assert max(map(abs, v)) < B
    w = [iv.mpf(mp.nstr(a, 65)) for a in v]
    t1, u1, width1 = map(iv.mpf, [t0, u0, width0])
    val, g, _, _ = evaluate(t1, u1, width1, w, ctx=iv)
    lower = val-iv.mpf(2)*iv.mpf(mp.nstr(B, 20))*sum(map(abs, g))
    mid = iv.mpf(mp.nstr(length, 58))
    assert lower > mid-iv.mpf('1e-42') and val < mid+iv.mpf('1e-42')
    return length, d, length/d-1


if __name__ == "__main__":
    for t, u, width in [("2", "2", "2.5"), ("-1.2", "1.8", "2.5")]:
        print("Fermi t,u,width:", t, u, width)
        for n in [2, 4, 8, 16, 32, 64, 128, 256]:
            length, d, rel = test(t, u, width, n)
            if n == 2:
                print("hyperbolic distance:", mp.nstr(d, 18))
                print("steps  chain distance  relative error  n^2 times error")
            print(n, mp.nstr(length, 18), mp.nstr(rel, 9), mp.nstr(n*n*rel, 9))
    print("All 16 interval evaluations passed at tolerance 1e-42 before display rounding.")
