#!/usr/bin/env python3
"""Independent finite and numerical checks for maximal.tex, using only Python's standard library.

The four-phase moment identities are tested exactly over the rationals. The frequency
and weighted-profile checks are floating-point diagnostics, not interval proofs.
"""

from fractions import Fraction as Q
from itertools import product
from math import ceil, cos, exp, factorial, floor, fsum, log, pi, prod, sin, sqrt


def check_moments():
    directions = [(1, 0), (3, 4), (5, 12), (20, 21), (8, 15)]
    for count in range(1, len(directions) + 1):
        for a in [Q(1, 9), Q(1, 2), Q(1)]:
            laws = []
            for x, y in directions[:count]:
                r = int(sqrt(x*x+y*y))
                assert r*r == x*x+y*y
                laws.append([1+a*v/r for v in (x, -x, y, -y)])
            scores = [prod(row) for row in product(*laws)]
            assert min(scores) >= 0
            mean, second, fourth = [sum(z**j for z in scores)/len(scores)
                                     for j in (1, 2, 4)]
            assert mean == 1
            assert second == (1+a*a/2)**count
            assert fourth <= second**8
    print("Exact four-phase product moments: 15 cases passed.")


def bisect(fun, lo, hi):
    flo = fun(lo)
    assert flo * fun(hi) <= 0
    for _ in range(62):
        mid = (lo+hi)/2
        if flo*fun(mid) <= 0:
            hi = mid
        else:
            lo = mid
    return (lo+hi)/2


def check_chebyshev():
    # Normalized multiplier of exp(-x^4). Composite Simpson and a Taylor series
    # at its first positive zero give numerically stable divided differences.
    size = 1024
    xs = [2.4*j/size for j in range(size+1)]
    weights = [(1 if j in (0, size) else 4 if j%2 else 2)*exp(-x**4)
               for j, x in enumerate(xs)]
    norm = fsum(weights)
    def phi(s):
        return fsum(w*cos(s*x) for x, w in zip(xs, weights))/norm
    z = bisect(phi, 2, 4)
    coeff = [fsum(w*x**j*cos(z*x+pi*j/2) for x, w in zip(xs, weights))
             / (norm*factorial(j)) for j in range(1, 30)]
    def divided(d):
        out = 0.
        for c in reversed(coeff):
            out = c + d*out
        return out
    delta = 0.12
    a = z*coeff[0]
    def residual(x, y):
        r = 1+delta*y
        return log(z*divided(z*delta*(x-y)/r)/(a*r))
    size, mode = 100, 24
    angles = [pi*(j+.5)/size for j in range(size)]
    points = [cos(theta) for theta in angles]
    mat = [[residual(x,y) for y in points] for x in points]
    cs = [[cos(k*theta) for theta in angles] for k in range(1, mode+1)]
    w = [1.]*size
    for _ in range(16):
        h = [fsum(v*u for v,u in zip(row,w))/size for row in mat]
        q = [2*fsum(v*u for v,u in zip(row,h))/size for row in cs]
        w = [1+fsum((k+1)*v*cs[k][j] for k,v in enumerate(q)) for j in range(size)]
        assert min(w)>0
    def inverse(theta):
        def error(b):
            return b+fsum(c*sin((k+1)*b) for k,c in enumerate(q))-theta
        return bisect(error, 0, pi)
    def T(theta):
        return 1+delta*cos(inverse(theta))
    print("Quartic multiplier, zero %.12f, minimum angular density %.8f."%(z,min(w)))
    for k in (3, 5, 9, 17, 33):
        nodes = [T(pi*(j+.5)/k) for j in range(k)]
        logratios = []
        for j in range(151):
            theta = pi*(j+.193)/151
            t = T(theta)
            if abs(cos(k*theta)) < .07:
                continue
            # Recompute each product from Simpson quadrature, without Taylor.
            p = prod(phi(z*t/y) for y in nodes)
            logratios.append(log(abs(p/cos(k*theta))))
        spread = max(logratios)-min(logratios)
        assert k*spread < 0.02 and max(logratios) < -0.5*k
        print("  degree %2d  log-amplitude spread %.2e  log-amplitude/k %.6f" %
              (k, spread, fsum(logratios)/(len(logratios)*k)))


def check_bands():
    # Weighted variance and metric in Section 7, integrated over lattice spacings.
    # The kernel shape is a compact smooth bump. Its overall constant cancels.
    r0 = 1/sqrt(2)
    xs = [r0*j/160 for j in range(160)]
    weights = [exp(-x*x-1/(1-(x/r0)**2))*(1 if i else .5)
               for i, x in enumerate(xs)]
    step, half = .025, 4000
    b = [fsum(w*cos(j*step*x) for x,w in zip(xs, weights))
         for j in range(half+1)]
    def profile(z):
        pos = abs(z)/step
        if pos>=half:
            return 0.
        k = floor(pos)
        return b[k]+(pos-k)*(b[k+1]-b[k])
    normal = fsum(z*z for z in b[1:])*2 + b[0]**2
    print("Relative weighted profiles with averaging over the frequency interval.")
    for N in [1024, 4096, 16384, 65536]:
        q, L = N/r0, 10*sqrt(log(N))
        H = [0.]
        for k in range(1, ceil(2*N/L)+2):
            H.append(H[-1]+1/k)
        def weightsum(v):
            assert N/3 < v < 2*N
            return N/v*(H[floor(v/L)]-H[ceil(v/(2*L))-1])
        def weight(t):
            return fsum(b[abs(j)]**2 * weightsum((q+j*step)/t)
                        for j in range(-half,half+1))/(t*normal*r0*log(2))
        def metric(t,h):
            def summand(j):
                v = (q+j*step)/t
                return weightsum(v)*(b[abs(j)]-profile((t+h/N)*v-q))**2
            return fsum(summand(j) for j in range(-half,half+1))/(t*normal*r0*log(2))
        ages = [1+j/20 for j in range(21)]
        deviation = max(abs(weight(t)-1) for t in ages)
        m1, m2, m3 = (min(metric(t,h) for t in ages) for h in (.25, 1, 4))
        assert deviation < 0.08 and 0 < m1 < m2 < m3
        print("  N=%5d  max variance error %.3e  min distances %.5f, %.5f, %.5f" %
              (N, deviation, m1, m2, m3))


if __name__ == "__main__":
    check_moments()
    check_chebyshev()
    check_bands()

