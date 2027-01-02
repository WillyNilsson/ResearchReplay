"""Finite symmetric Fourier truncations for Hill projections.

Requires mpmath. These point estimates do not certify interval bounds.
The input potentials here are real Fourier coefficients of complex
two-harmonic functions. Reversal conjugates the transpose of the finite
matrix to itself at the antiperiodic endpoint.
"""
import mpmath as mp
mp.mp.dps = 135


def measurement(n, tail, rplus, rminus, cplus, cminus):
    # Positive and negative harmonics, indexed in units of 2.
    v = {1: -4*rplus*cplus, 2: -cplus*cplus,
         -1: -4*rminus*cminus, -2: -cminus*cminus}
    lo, hi = -n-2*tail, n+2*tail
    size = n+2*tail+1
    kept = (tail, n+tail)
    eliminated = [i for i in range(size) if i not in kept]

    def reduce(w, lift=False):
        # Sparse order-two elimination of the original ungauged matrix.
        # Keep frequencies -n,n. Holding two columns throughout increases
        # the active width by at most two.
        rows = []
        for i in range(size):
            j = lo+2*i
            row = {i: w-j*j}
            for h in v:
                if 0 <= i-h < size:
                    row[i-h] = -v[h]
            rows.append(row)
        for i in eliminated:
            current = rows[i]
            pivot = current[i]
            for j in list(current):
                if j == i:
                    continue
                dest = rows[j]
                if i not in dest:
                    continue
                factor = dest.pop(i)/pivot
                for pos, entry in current.items():
                    if pos != i:
                        dest[pos] = dest.get(pos, 0)-factor*entry
        i, j = kept
        d = (rows[i][i]+rows[j][j])/2
        upper, lower = rows[i][j], rows[j][i]
        if not lift:
            return d, upper, lower

        # Lift the endpoint kernel back to Fourier coefficients.
        vec = [mp.mpf(0)]*size
        if abs(upper) >= abs(lower):
            vec[i], vec[j] = mp.mpf(1), -d/upper
        else:
            vec[i], vec[j] = -d/lower, mp.mpf(1)
        for pos in reversed(eliminated):
            row = rows[pos]
            vec[pos] = -mp.fsum(x*vec[k] for k, x in row.items()
                                 if k != pos)/row[pos]
        return (mp.fsum(abs(q)**2 for q in vec) /
                abs(mp.fsum(x*y for x, y in zip(vec, reversed(vec)))))

    # Find the central diagonal zero first. The dispersion zero is
    # solved in the local scale indicated by this finite matrix.
    x = mp.findroot(lambda x: reduce(x)[0], (mp.mpf(n*n), mp.mpf(n*n)+1),
                    tol=mp.mpf("1e-107"), verify=False, maxsteps=15)
    d, up, down = reduce(x)
    scale = mp.sqrt(up*down)
    assert abs(d) < abs(scale)*mp.mpf("1e-40")

    def scalar(y):
        d, up, down = reduce(x+scale*y)
        return (d*d-up*down)/(scale*scale)

    roots = []
    norms = []
    for sign in (-1, 1):
        y = mp.findroot(scalar, (sign, sign*mp.mpf("1.1")),
                        tol=mp.mpf("1e-52"), verify=False, maxsteps=15)
        assert abs(scalar(y)) < mp.mpf("1e-32")
        roots.append(y)
        norms.append(reduce(x+scale*y, True))
    assert abs(roots[0]-roots[1]) > 1
    return sum(norms)/2


def main():
    for plus, minus, cp, cm in (("0.19", "0.32", "1", "1"),
                                ("0.19", "0.32", "1", "0.5"),
                                ("0", "0.32", "1", "1")):
        print("r+,r-,c+,c-", plus, minus, cp, cm)
        params = tuple(mp.mpf(v) for v in (plus, minus, cp, cm))
        r1, r2, c1, c2 = params
        for n in (5, 9, 13):
            w = measurement(n, 15, *params)
            ref = measurement(n, 20, *params)
            difference = abs(w/ref-1)
            assert difference < mp.mpf("1e-8")
            if r1:
                b1 = abs(mp.sinpi(r1))*c1**n
                b2 = abs(mp.sinpi(r2))*c2**n
                expected = (b1+b2)/(2*mp.sqrt(b1*b2))
            else:
                expected = (2*n/(mp.e*c1))**n
            print("  N=%2d  norm=%s  ratio=%s  change=%s" %
                  (n, mp.nstr(ref, 8), mp.nstr(ref/expected, 9),
                   mp.nstr(difference, 3)))


if __name__ == "__main__":
    main()
