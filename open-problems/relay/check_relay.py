"""Finite enumeration and derivative checks for relay.tex.
Requires Python 3 and NumPy. No computation is used in the proof.
"""
import math
import random
import numpy as np

rng = random.Random(20261227)
nrng = np.random.default_rng(20261227)


def make_case(regime):
    n = rng.randrange(4, 8)
    m = rng.randrange(5, 10)
    arcs = [rng.sample(range(n), rng.randrange(2, n)) for _ in range(m)]
    arcs[0] = [0, rng.randrange(1, n)]
    both = [(regime == 0 or (regime == 2 and rng.random() < 0.5))
            for _ in range(m)]
    q = rng.choice((1., 1.2, 1.5, 2., 3., 10.))
    terminal = rng.sample(range(1, n), rng.randrange(2, n))
    p = nrng.uniform(.09, .91, m)
    x = np.arange(2**m)[:, None] >> np.arange(m) & 1
    reach = np.zeros((2**m, n), dtype=bool)
    reach[:, 0] = True
    hyper = [(j, e) for j, e in enumerate(arcs) if both[j]]
    cc = np.tile(np.arange(n), (2**m, 1))
    for j, e in hyper:
        included = (cc[:, :, None] == cc[:, None, e]).any(axis=2)
        cc = np.where(included & (x[:, j] > 0)[:, None], cc[:, e[0], None], cc)
    components = (cc == np.arange(n)).sum(axis=1)
    for _ in range(n):
        for j, e in enumerate(arcs):
            if both[j]:
                reach[:, e] |= (reach[:, e].any(axis=1) & (x[:, j] > 0))[:, None]
            else:
                reach[:, e[1]] |= reach[:, e[0]] & (x[:, j] > 0)
    hits = reach[:, terminal].astype(float)
    y = nrng.uniform(0., 1., (m, len(terminal)))
    y *= nrng.binomial(1, .6, size=y.shape)
    base = nrng.uniform(.1, 1., len(terminal))
    err = .005 + .98 * base * np.exp(-x @ y * rng.uniform(.25, 1.8))
    failure = np.min(np.where(hits > 0, err, 1.), axis=1)
    prob = np.prod(np.where(x > 0, p, 1.-p), axis=1) * q**components
    atom0 = prob*(1-x[:, 0])
    atom1 = prob*x[:, 0]
    atom0 /= atom0.sum()
    atom1 /= atom1.sum()
    return rng.uniform(.1, .9), atom0, atom1-atom0, hits, err, failure


def audit(case):
    p, atom0, slope, hits, err, fail = case
    drop = rng.choice((.1, .25, .6))
    # No sorting. Keep the same arbitrary terminal order throughout.
    avoid = np.column_stack([np.ones(len(hits)), drop**hits.cumsum(axis=1)])
    atom = atom0 + p * slope
    z = atom @ fail
    d = -(slope @ fail) / z
    x = atom @ err
    di = -(slope @ err) / x
    y = di - d
    r = atom @ avoid
    delta = -np.diff(np.log(r))
    h = -(slope @ avoid)/r
    inc = np.diff(h)
    assert min(d, min(di), min(delta), min(inc)) > -2.e-11
    a = np.maximum(0., np.log(z/x))
    w = a*a*np.exp(-a)
    wp = (2*a-a*a)*np.exp(-a)
    W = 2 - (2+2*a+a*a)*np.exp(-a)
    rhs = (4*d*d + (np.diff(h*h)-2*d*inc)@W +
           2*inc@(w*y) + delta@((w+wp)*y*y))
    assert rhs > -2.e-11

    def integral(param):
        prob = atom0 + param * slope
        mean = prob @ fail
        aa = np.maximum(0., np.log(mean/(prob @ err)))
        return 4*math.log(mean) - np.diff(np.log(prob @ avoid)) @ (
            2 - (2+2*aa+aa*aa)*np.exp(-aa))

    step = .00035
    fm, f1, f, f2, fp = [integral(p + j*step) for j in (-2, -1, 0, 1, 2)]
    first = (fm - 8*f1 + 8*f2 - fp)/(12*step)
    second = (-fm + 16*f1 - 30*f + 16*f2 - fp)/(12*step**2)
    lhs = second - 2*d*first
    assert f <= 1.e-10
    return abs(lhs-rhs)/(1.+abs(rhs)), len(inc), min(inc)


if __name__ == '__main__':
    tested = 1500
    errors, segments, minimum = zip(*(audit(make_case(i % 3))
                                       for i in range(tested)))
    print('graphs checked', tested)
    print('total terminal increments', sum(segments))
    print('smallest tested increment derivative', min(minimum))
    print('max curvature discrepancy divided by 1+abs(rhs)', max(errors))
    assert max(errors) < 2.e-5
