"""Illustrative high-critical-value checks via Fourier continued fractions.

Requires mpmath. These are point estimates with a truncation comparison,
not interval bounds. The proof does not depend on them.
"""
import mpmath as mp
mp.mp.dps = 205
t = mp.mpf("0.04")
nome = mp.exp(-mp.pi*mp.ellipk(1-t)/mp.ellipk(t))
half = mp.mpf("0.5")


def critical_ratio(N, inputs, depth):
    r = [mp.mpf(v) for v in inputs]
    p, b, d, g = (r[0]+r[1], r[0]-r[1], r[2]+r[3], r[2]-r[3])
    a, b, c, d = [-2*mp.cospi(x) for x in (p, b, d, g)]
    P, Q, H = a*b+c*d, a*c+b*d, a*d+b*c
    D = a*a+b*b+c*c+d*d+a*b*c*d
    eps = (-1)**N
    L = Q+eps*H
    M = D+2*eps*P-H*H/4
    power, factor = (1, L) if abs(L) > mp.mpf("1e-70") else (2, M)
    assert abs(factor) > mp.mpf("1e-30")
    predicted = factor*nome**(N*power)
    m1, m2, m3, m4 = [v-half for v in r]
    nu = half*N
    lo = -nu-depth
    # Characteristic determinant and derivative in u of the finite
    # Fourier truncation on [-nu-depth, nu+depth]. Division by fixed
    # free diagonal entries removes a large uninteresting factor.
    def pair(u, delta):
        f, old, fu, oldu = mp.mpf(1), mp.mpf(0), mp.mpf(0), mp.mpf(0)
        norm = 1
        for offset in range(N+2*depth+1):
            j = lo+offset
            z = j+delta
            diag = (-(1+t)*z*z+t*(m1+m2-m3-m4)*z -
                    t*(m1*m2+m3*m4)+(t-1)*u)
            link = t*(z-1-m1)*(z-1-m2)*(z+m3)*(z+m4)
            newnorm = nu*nu-j*j if abs(j) != nu else 1
            g = (diag*f-link*old/norm)/newnorm
            gu = ((t-1)*f+diag*fu-link*oldu/norm)/newnorm
            f, old, fu, oldu = g, f, gu, fu
            norm = newnorm
        return f, fu

    # Estimate the central energy by Newton iteration on the first
    # derivative at the resonant multiplier. Locate the true critical
    # point by the two-variable equation det=det_u=0.
    center = mp.findroot(lambda u: pair(u, 0)[1],
                         (-nu**2, -nu**2+mp.mpf(".02")))
    scale = mp.sqrt(-predicted)/(2*mp.pi)
    def system(u, v):
        f, fu = pair(u, scale*v)
        return f/predicted, fu
    u, v = mp.findroot(system, (center, 1),
                       tol=mp.mpf("1e-52"), verify=False, maxsteps=12)
    residual = max(map(abs, system(u, v)))
    assert residual < mp.mpf("1e-35"), (N, power, residual)
    return power, -4*mp.sinpi(scale*v)**2/predicted


def main():
    for inputs in (["0.19", "0.37", "0.41", "-0.29"],
                   ["0", "0.37", "0.41", "-0.29"]):
        print("r =", ", ".join(inputs))
        for N in (5, 9, 15, 23):
            power, ratio = critical_ratio(N, inputs, 78)
            _, reference = critical_ratio(N, inputs, 94)
            change = abs(ratio-reference)
            assert change < mp.mpf("1e-9"), (N, power, change)
            print("  N=%2d  power=%d  ratio=%s  change=%s" %
                  (N, power, mp.nstr(mp.chop(reference, tol=mp.mpf('1e-14')), 12),
                   mp.nstr(change, 3)))


if __name__ == "__main__":
    main()
