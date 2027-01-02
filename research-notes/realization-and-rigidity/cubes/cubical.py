"""Small independent checks for Cubical.tex, Python 3 standard library.
No tensor-spectrum computation and no replacement for a proof.
Run with python3 -B cubical.py at the root of the draft directory.
"""

from fractions import Fraction as F
from itertools import combinations, product
from random import Random


def admissible(x, rules):
    return all(not x[i] or x[j] == value for (i, j), value in rules.items())


def cases(n):
    """Enumerate all reverse linear extensions on n ordered slots.
    Filter candidate 0/1 rules by all singleton and pair projections.
    Rules are x_i>0 => x_j=0 (conflicting), or x_i>0 => x_j=2
    (predecessor). The remaining pairs can be free simultaneously.
    """
    pairs = list(combinations(range(n), 2))
    universe = list(product(range(3), repeat=n))
    for constraints in product((None, 0, 2), repeat=len(pairs)):
        rules = {pair: v for pair, v in zip(pairs, constraints) if v is not None}
        points = [x for x in universe if admissible(x, rules)]
        if any(not any(x[i] == 1 for x in points) for i in range(n)):
            continue
        if any(not any(x[i] == x[j] == 1 for x in points)
               for i, j in pairs if (i, j) not in rules):
            continue
        yield rules, points


def schedule(a, b, points, rules):
    """Orientation by strict halfspace inclusion, then integral test jobs."""
    active = [i for i in range(len(a)) if a[i] != b[i]]
    side = {i: {x for x in points
                if (b[i] - a[i]) * (2 * x[i] - b[i] - a[i]) > 0}
            for i in active}
    before = {i: [j for j in active if side[i] < side[j]] for i in active}
    for i, j in combinations(active, 2):
        assert ((i, j) in rules) == (i in before[j] or j in before[i])
    end = {}
    start = {}
    for i in sorted(active, key=lambda x: -len(side[x])):
        start[i] = max((end[j] for j in before[i]), default=0)
        end[i] = start[i] + 1 + (i + a[i] + b[i]) % 4
    for t in range(max(end.values(), default=0)):
        # In a time step, interior values can all be replaced by 1
        # because the rules only distinguish zero, interior and full.
        x = tuple(u if i not in start or t < start[i] else
                  v if end[i] <= t else 1 for i, (u, v) in enumerate(zip(a, b)))
        assert admissible(x, rules)
        moving = [i for i in active if start[i] <= t < end[i]]
        assert all(ij not in rules for ij in combinations(moving, 2))


def metric(x, rules, scale):
    weights = []
    for j in range(len(x)):
        weights.append(1 + sum(weights[i] * (scale * x[i]) ** 2
                               for i in range(j) if (i, j) in rules))
    return weights


def calibration(n, rules, rng):
    """Exact squared norms and dual differential on every noncrossing set."""
    x = [F(rng.randint(-6, 6), rng.randint(1, 5)) for _ in range(n)]
    scale = F(rng.randint(1, 21), rng.randint(1, 7))
    weights = metric(x, rules, scale)
    assert weights == metric([scale * z for z in x], rules, F(1))
    count = 0
    for mask in product((False, True), repeat=n):
        C = [i for i in range(n) if mask[i]]
        if not all(ij in rules for ij in combinations(C, 2)):
            continue
        denominator = F(1)
        value = F(0)
        for j in C:
            assert weights[j] >= denominator
            term = (scale * x[j]) ** 2
            value += term / ((1 + term) * weights[j])
            denominator *= 1 + term
            assert value <= 1 - 1 / denominator < 1
        count += 1
    return count


def chain_certificates():
    """Designed schedules with known primal and dual optima.
    Event j occurs at integer clock j. A job (i,j) runs in (i,j).
    Its speed to power p is its probability in a flow from 0 to L.
    Test the exact identities after division by fractional powers.
    """
    samples = [
        # The N-poset with two critical paths and one shorter chain.
        (3, [[(0, 1, 'a'), (1, 3, 'c')],
             [(0, 2, 'b'), (2, 3, 'd')]], [2, 4]),
        # Five jobs with crossing time intervals as in AOS Proposition 8.5.
        (3, [[(0, 1, 'a'), (1, 2, 'c'), (2, 3, 'e')],
             [(0, 1, 'a'), (1, 3, 'd')],
             [(0, 2, 'b'), (2, 3, 'e')]], [3, 5, 7]),
    ]
    for L, paths, numerator in samples:
        jobs = sorted({job for path in paths for job in path})
        r = {j: F(sum(k for k, path in zip(numerator, paths) if j in path),
                  sum(numerator)) for j in jobs}
        # Primal, speed^p = 1 on each time interval.
        for t in range(L):
            assert sum(r[j] for j in jobs if j[0] <= t < j[1]) == 1
        # Dual, Delta_i = (finish-start) r_i^(1/p).
        assert sum((j[1] - j[0]) * r[j] for j in jobs) == L
        assert all(F(0) < x <= F(1) for x in r.values())
        for size in range(1, len(jobs) + 1):
            for chain in combinations(jobs, size):
                if all(i[1] <= j[0] for i, j in combinations(chain, 2)):
                    assert sum(j[1] - j[0] for j in chain) <= L
    return len(samples)


def main():
    n = 4
    rng = Random(107)
    systems = oriented = tested = 0
    for rules, points in cases(n):
        systems += 1
        vertices = [x for x in points if 1 not in x]
        for a, b in product(vertices, repeat=2):
            schedule(a, b, vertices, rules)
            oriented += 1
        for trial in range(32):
            a, b = rng.choice(points), rng.choice(points)
            schedule(a, b, points, rules)
            oriented += 1
            tested += calibration(n, rules, rng)
    print("ordered four-slot systems passing projection checks", systems)
    print("admissible schedules checked", oriented)
    print("exact calibration inequalities checked by chain", tested)
    print("flow/schedule equality cases", chain_certificates())


if __name__ == "__main__":
    main()
