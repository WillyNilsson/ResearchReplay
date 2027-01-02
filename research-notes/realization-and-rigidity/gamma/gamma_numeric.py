"""Numerical contour test of the two-pole displacement in (9).

Requires mpmath. These point estimates are not interval enclosures.
The test uses the ordinary integrals on the right of (5), including
the connector between finite endpoints. It tests their residue signs,
and does not test the asymptotic error estimate in (5).
"""
import mpmath as mp


def test(sign, radius, digits):
    with mp.workdps(digits):
        pi, two_pi_i = mp.pi, 2*mp.pi*1j
        y = mp.root(radius, 3)*mp.exp(-sign*1j*pi/6)
        g = y**3 + y*y/3 - y/4 + mp.mpf(1)/7 + 1/y
        w = sign*1j
        upper = (5+1j)*pi*w
        lower = (5-1j)*pi*w
        coeff = [mp.bernoulli(2*k)/mp.factorial(2*k)
                 for k in range(1, digits//7+4)]

        def integrand(z):
            if abs(z) < mp.mpf("0.0001"):
                b = mp.polyval(list(reversed(coeff)), z*z)
            else:
                b = (1/mp.expm1(z)-1/z+mp.mpf("0.5"))/z
            return mp.exp(-g*z)*b

        def radial(b):
            return mp.quad(integrand,
                           [0, b/4, b/2, 3*b/4, b], method="gauss-legendre")

        connector = mp.quad(integrand, [upper, lower], method="gauss-legendre")
        contour = radial(upper)-radial(lower)+connector
        first = -sign*mp.exp(-sign*two_pi_i*g)
        second = -sign*mp.exp(-sign*2*two_pi_i*g)/2
        residual = abs((contour-first)/second-1)
        return contour, first, second, residual


if __name__ == "__main__":
    for sign, radius in ((1, 5), (-1, 7)):
        first_run = test(sign, radius, 78)
        contour, first, second, residual = test(sign, radius, 96)
        with mp.workdps(96):
            diff = abs((first_run[0]-contour)/second)
            print("sign=%+d  |X|=%d  |first|=%s  |second|=%s" %
                  (sign, radius, mp.nstr(abs(first), 8), mp.nstr(abs(second), 8)))
            print("  residual/|second|=%s  repeat change/|second|=%s" %
                  (mp.nstr(residual, 3), mp.nstr(diff, 3)))
            assert residual < mp.mpf("1e-37")
            assert diff < mp.mpf("1e-26")

