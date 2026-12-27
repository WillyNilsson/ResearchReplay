"""Numerical audit of alternative.tex. Run with Python 3 and NumPy.

Enumerate every edge configuration. Compare the curvature from a five-point
stencil with the sum of four nonnegative terms, with u(s)=s exp(-s/2).
Split all quadrature at moving thresholds. These checks do not enter the proof.
"""
import math
import random
import numpy as np
from numpy.polynomial.legendre import leggauss

nodes, weights = leggauss(28)
rng = random.Random(20261227)
nrng = np.random.default_rng(20261227)


def make_case(regime):
    n = rng.randrange(4, 8)
    m = rng.randrange(5, 10)
    arcs = [tuple(rng.sample(range(n), 2)) for _ in range(m)]
    arcs[0] = (0, rng.randrange(1, n))
    both = [(regime == 0 or (regime == 2 and rng.random() < 0.5))
            for _ in range(m)]
    terminal = rng.sample(range(1, n), rng.randrange(2, n))
    p = nrng.uniform(.09, .91, m)
    x = np.arange(2**m)[:, None] >> np.arange(m) & 1
    reach = np.zeros((2**m, n), dtype=bool)
    reach[:, 0] = True
    for _ in range(n):
        for j, (a, b) in enumerate(arcs):
            reach[:, b] |= reach[:, a] & (x[:, j] > 0)
            if both[j]:
                reach[:, a] |= reach[:, b] & (x[:, j] > 0)
    hits = reach[:, terminal].astype(float)
    y = nrng.uniform(0., 1., (m, len(terminal)))
    y *= nrng.binomial(1, .6, size=y.shape)
    base = nrng.uniform(.1, 1., len(terminal))
    err = .005 + .98 * base * np.exp(-x @ y * rng.uniform(.25, 1.8))
    failure = np.min(np.where(hits > 0, err, 1.), axis=1)
    atom = np.prod(np.where(x[:, 1:] > 0, p[1:], 1.-p[1:]), axis=1)
    slope = atom * (2 * x[:, 0] - 1)
    return p[0], atom*(1-x[:, 0]), slope, hits, err, failure


def audit(case):
    p, atom0, slope, hits, err, fail = case
    theta = rng.choice((.2, 1., 3., 9.))
    atom = atom0 + p * slope
    z = atom @ fail
    d = -(slope @ fail) / z
    x = atom @ err
    di = -(slope @ err) / x
    y = di - d
    assert min(d, min(di)) > -2.e-12
    a = np.log(z/x)
    knots = np.unique(np.maximum(0., a))
    if knots[0] > 0:
        knots = np.r_[0., knots]

    def integral(param):
        prob = atom0 + param * slope
        mean = prob @ fail
        aa = np.log(mean/(prob @ err))
        value = 4*math.log(mean)
        kk = sorted(set([0.] + list(np.maximum(0., aa))))
        for left, right in zip(kk, kk[1:]):
            scale = (right-left)/2
            s = (left+right)/2 + scale * nodes
            v = theta * np.maximum(0., aa[:, None]-s)
            g = prob @ np.exp(-hits @ v)
            value -= (np.log(g) * s**2 * np.exp(-s)) @ weights * scale
        return value

    step = .00035
    fm, f1, f, f2, fp = [integral(p + j*step) for j in (-2, -1, 0, 1, 2)]
    first = (fm - 8*f1 + 8*f2 - fp)/(12*step)
    second = (-fm + 16*f1 - 30*f + 16*f2 - fp)/(12*step**2)
    lhs = second - 2*d*first
    rhs = 4*d*d*math.exp(-knots[-1])
    hard = 4*math.log(z)
    min_cov = 0.
    for left, right in zip(knots, knots[1:]):
        scale = (right-left)/2
        svals = (left+right)/2 + scale * nodes
        active = a > (left+right)/2
        hard_g = atom[(hits[:, active].sum(axis=1) == 0)].sum()
        hard -= math.log(hard_g) * (svals**2*np.exp(-svals)) @ weights * scale
        for s, weight in zip(svals, weights):
            r = np.exp(-theta * (hits @ np.maximum(0., a - s)))
            g = atom @ r
            nu = atom * r / g
            h = -(slope @ r) / g
            rho = nu @ hits
            drho = (slope * r) @ hits / g + rho*h
            cov = (hits.T * nu) @ hits - np.outer(rho, rho)
            min_cov = min(min_cov, min(drho), cov.min())
            pairs = np.triu(cov*np.outer(active, active)
                             * (y[:, None]-y)**2, k=1).sum()
            value = (s*h-2*d)**2
            value += 2*s*s*theta*(active @ (drho*di))
            value += 2*s*theta*(active @ (rho*y*y))
            value += s*s*theta*theta*pairs
            rhs += weight * scale * value * math.exp(-s)
    allerr = x.max()
    avoid = atom[hits.sum(axis=1)==0].sum()
    delta = (z-avoid)/(1-avoid) if avoid < 1.-1.e-11 else 0.
    if delta > 0:
        necessary = delta*math.exp(-2*math.sqrt((1-delta)/delta) *
                                   (math.pi-math.asin(math.sqrt(delta))))
        assert necessary <= allerr + 2.e-12
    assert f <= 1.e-10 and hard <= 1.e-10 and rhs >= -1.e-10
    assert min_cov >= -1.e-10
    return abs(lhs-rhs)/(1.+abs(rhs)), len(knots)-1, min_cov


if __name__ == '__main__':
    tested = 450
    errors, segments, minimum = zip(*(audit(make_case(i % 3))
                                       for i in range(tested)))
    print('graphs checked', tested)
    print('positive threshold intervals', sum(segments))
    print('smallest tested covariance or conditional derivative', min(minimum))
    print('max curvature discrepancy divided by 1+abs(rhs)', max(errors))
    assert max(errors) < 2.e-6
