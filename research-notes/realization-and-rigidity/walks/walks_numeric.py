"""Independent finite Fourier calculation for the antiperiodic gap note.

Uses mpmath. These point estimates illustrate convergence without providing
interval enclosures. Work in the original Fourier matrix, not the gauge.
"""
from math import factorial
import mpmath as mp
mp.mp.dps = 290
a = 1
b = -4


def measured(n, tail):
    frequencies = range(-n-2*tail, n+2*tail+1, 2)
    # Principal minors of lambda-L for steps -2,+4, and derivatives.
    def determinant(w):
        f, f1, f2 = mp.mpf(1), 0, 0
        g, g1, g2 = 0, 0, 0
        k, k1, k2 = 0, 0, 0
        for j in frequencies:
            x = w-j*j
            k, k1, k2 = x*k+2*g-a*a*b*k2, k, k1
            g, g1, g2 = x*g+f-a*a*b*g2, g, g1
            f, f1, f2 = x*f-a*a*b*f2, f, f1
        return f, g, k

    w = mp.mpf(n*n)
    for _ in range(12):
        _, g, k = determinant(w)
        w -= g/k
    f, g, k = determinant(w)
    delta = mp.sqrt(-2*f/k)
    roots = []
    norms = []
    for z in (w-delta, w+delta):
        for _ in range(5):
            f, g, _ = determinant(z)
            z -= f/g
        roots.append(z)
        # Reversal conjugates the transpose of the finite matrix to
        # itself. A right eigenvector v gives left row reverse(v)^T.
        vec = [mp.mpf(1)]
        for j in frequencies:
            x = z-j*j
            vec.append((x*vec[-1]-b*(vec[-3] if len(vec) >= 3 else 0))/a)
        residue = vec.pop()
        assert abs(residue) < mp.mpf("1e-80")*max(map(abs, vec))
        norms.append(mp.fsum(abs(v)**2 for v in vec) /
                     abs(mp.fsum(x*y for x, y in zip(vec, reversed(vec)))))
    assert abs(norms[0]/norms[1]-1) < mp.mpf("0.01")
    return abs(roots[1]-roots[0]), sum(norms)/2


def main():
    print("Original Fourier matrix with a=1 and b=-4")
    for n in (5, 9, 13, 17, 21):
        m = (n-1)//2
        expected = 2*mp.mpf(factorial(m))**2/(n*4**m*factorial(2*m)**4)
        g0, p0 = measured(n, 19)
        gap, projection = measured(n, 25)
        change = max(abs(gap/g0-1), abs(projection/p0-1))
        assert change < mp.mpf("1e-9"), (n, change)
        ratio1 = gap/expected
        ratio2 = projection*gap*(4**(n-1)*factorial(n-1)**2)
        print("  n=%2d  gap=%s  gap ratio=%s  norm ratio=%s  change=%s" %
              (n, mp.nstr(gap, 6), mp.nstr(ratio1, 11),
               mp.nstr(ratio2, 11), mp.nstr(change, 3)))


if __name__ == "__main__":
    main()
