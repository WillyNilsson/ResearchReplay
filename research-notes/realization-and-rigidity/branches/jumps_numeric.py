"""Independent high-order Riccati coefficients for one square torus.

Potential (4*wp+1)/9, invariants g2=4, g3=0, W=L, T=-iL.
The only active coupling has mu=5/6. Thus D=3 and all P terms vanish.
The nearest transverse singularities are at +/-2L.
Requires mpmath. Integers and fractions are exact until the final
elliptic integral is substituted. Reported values are point estimates.
"""
from fractions import Fraction
from math import factorial, prod
import mpmath as mp


def plus(poly, n, value):
    poly[n] = poly.get(n, 0)+value


def derivative(poly, index):
    # r_n is a polynomial in wp when n is odd, and wp' times
    # a polynomial when n is even. Use wp'^2=4 wp^3-4 wp.
    result = {}
    for j, a in poly.items():
        if index % 2:
            if j:
                plus(result, j-1, j*a)
        else:
            plus(result, j+2, (4*j+6)*a)
            plus(result, j, -(4*j+2)*a)
    return result


def coefficients(nmax):
    # Store sigma_n = 18^n r_n in integer coefficients.
    sigma = [None, {0: 1, 1: 4}]
    for n in range(1, nmax):
        current = derivative(sigma[n], n)
        for k in range(1, n//2+1):
            l = n-k
            factor = 1 if k == l else 2
            both_even = (k % 2 == 0 and l % 2 == 0)
            for i, a in sigma[k].items():
                for j, b in sigma[l].items():
                    value = factor*a*b
                    if both_even:
                        plus(current, i+j+3, 4*value)
                        plus(current, i+j+1, -4*value)
                    else:
                        plus(current, i+j, value)
        sigma.append({j: -9*a for j, a in current.items() if a})

    # For moments I_j=integral wp^j, I_j/I_{j-2}=(2j-3)/(2j-1)
    # follows by integrating the derivative of wp^(j-2) wp'.
    moments = [Fraction(1), Fraction(1)]
    for j in range(2, nmax+2):
        moments.append(moments[-2]*Fraction(2*j-3, 2*j-1))
    output = {}
    for n in range(1, nmax+1, 2):
        c = [Fraction(0), Fraction(0)]
        for j, a in sigma[n].items():
            c[j % 2] += a*moments[j]
        output[n] = tuple(x/18**n for x in c)
    return output


def compare(periods, n):
    length = mp.sqrt(2)*mp.ellipk(mp.mpf(1)/2)
    eta = mp.pi/length
    omega = 2*length
    residue = 3/(2*mp.pi*1j)

    def integral(j, transverse=False):
        if j % 2 == 0:
            return mp.mpf(0)
        a, b = [mp.mpf(v.numerator)/v.denominator for v in periods[j]]
        if transverse:
            return -1j*(a*length+b*eta)
        return a*length-b*eta

    ratio = -omega**(n+1)*integral(n+1, True)/(2*residue*factorial(n))
    # Darboux expansion of the logarithm in formula (8).
    # If exp(-2 f_W(k)) = 1 + sum A_j k^-j, the jth correction
    # to the ratio is A_j*omega^j/(n*(n-1)*...*(n-j+1)).
    coeff = [mp.mpf(1)]
    corrections = [mp.mpf(1)]
    for j in range(1, 7):
        coeff.append(-2*mp.fsum(k*integral(k)*coeff[j-k]
                                for k in range(1, j+1))/j)
        corrections.append(coeff[j]*omega**j/prod(range(n-j+1, n+1)))
    return ratio.real, [abs(ratio-mp.fsum(corrections[:j+1]))
                        for j in (0, 1, 3, 6)]


if __name__ == "__main__":
    moments = coefficients(113)
    mp.mp.dps = 90
    print("Borel index  ratio              absolute errors after 0,1,3,6 corrections")
    for n in (32, 48, 64, 80, 96, 112):
        ratio, errors = compare(moments, n)
        print("%4d   %s   %s" % (n, mp.nstr(ratio, 15),
                                 "  ".join(mp.nstr(v, 5) for v in errors)))
    assert errors[0] < mp.mpf(".02")
    assert errors[3] < mp.mpf("1e-8")

