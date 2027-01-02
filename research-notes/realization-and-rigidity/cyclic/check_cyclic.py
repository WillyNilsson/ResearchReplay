"""Exact finite checks for cyclic.tex. Standard library only, Python >= 3.9.

These small examples test coefficient signs, character ideals, monomial
charts and the counts in the jet argument. No geometry is inferred from
samples.
"""
from itertools import combinations, combinations_with_replacement, product
from math import gcd, prod


def determinant(rows):
    if not rows:
        return 1
    if len(rows) == 1:
        return rows[0][0]
    return sum((-1)**i * coeff * determinant(
        tuple(r[:i]+r[i+1:] for r in rows[1:]))
        for i, coeff in enumerate(rows[0]) if coeff)


def minimal_exponents(weights, prime, residue=1):
    """Minimal exponent vectors under componentwise comparison."""
    vectors = []
    for u in product(range(prime), repeat=len(weights)):
        if sum(x*w for x, w in zip(u, weights)) % prime != residue:
            continue
        if not any(all(a <= b for a, b in zip(v, u)) for v in vectors):
            vectors.append(u)
    return vectors


def compact_faces(points):
    """Find all compact lower facets by integral supporting equations."""
    n = len(points[0])
    faces = set()
    for rows in combinations(points, n):
        value = determinant(rows)
        if not value:
            continue
        # Cramer's rule for rows * normal = value * ones.
        coeffs = tuple(determinant(tuple(
            r[:i]+(1,)+r[i+1:] for r in rows)) for i in range(n))
        if value < 0:
            value = -value
            coeffs = tuple(-x for x in coeffs)
        if min(coeffs) <= 0:
            continue
        offsets = [sum(x*y for x, y in zip(v, coeffs))-value
                   for v in points]
        if min(offsets) < 0:
            continue
        faces.add(frozenset(i for i, t in enumerate(offsets) if t == 0))
    return faces


def multiplicity(points):
    """Integer volume by triangulating the facets, coned from zero."""
    n = len(points[0])
    compact = compact_faces(points)
    assert compact
    boundary = compact | {frozenset(i for i, pt in enumerate(points)
                                    if pt[j] == 0) for j in range(n)}

    def simplices(face, dim):
        if dim == 0:
            assert len(face) == 1
            yield tuple(face)
            return
        pivot = min(face)
        cuts = {face & wall for wall in boundary if not face <= wall}
        cuts.discard(frozenset())
        facets = [v for v in cuts if not any(v < u for u in cuts)]
        for sub in facets:
            if pivot not in sub:
                for s in simplices(sub, dim-1):
                    yield (pivot,)+s

    volume = 0
    for face in compact:
        for simplex in simplices(face, n-1):
            value = abs(determinant(tuple(points[j] for j in simplex)))
            assert value
            volume += value
    return volume


def lengths(points, limit):
    """Lengths modulo powers, using independent counts on monomial ideals."""
    n = len(points[0])
    powers = {(0,)*n}
    answer = [0]
    for _ in range(limit):
        powers = {tuple(x+y for x, y in zip(u, v))
                  for u in powers for v in points}
        powers = {u for u in powers if not any(
            v != u and all(x <= y for x, y in zip(v, u))
            for v in powers)}
        # Count boxes of height the first available last exponent.
        sizes = [min(u[i] for u in powers if u[i] == sum(u))
                 for i in range(n-1)]
        answer.append(sum(
            min(u[-1] for u in powers
                if all(x <= y for x, y in zip(u, pt)))
            for pt in product(*(range(k) for k in sizes))))
    return answer


def check_newton():
    checked = 0
    length_checks = 0
    for prime, top in [(2, 5), (3, 5), (5, 4), (7, 3), (11, 2)]:
        for n in range(1, top+1):
            for weights in combinations_with_replacement(range(1, prime), n):
                pts = minimal_exponents(weights, prime)
                mult = multiplicity(pts)
                assert mult*prod(weights) % prime == 1
                checked += 1
                if (n <= 2 and prime <= 7) or (n == 3 and prime <= 3):
                    sequence = lengths(pts, 2*n+2)
                    for _ in range(n):
                        sequence = [b-a for a, b in zip(sequence, sequence[1:])]
                    assert sequence[-2:] == [mult, mult]
                    length_checks += 1
    print("Newton coefficients:", checked,
          "including length comparisons:", length_checks)


def minima(weights, costs, p):
    """Shortest paths on the residue classes for all character costs."""
    values = [0] + [10**9]*(p-1)
    for _ in range(p):
        for j in range(p):
            for w, c in zip(weights, costs):
                values[(j+w) % p] = min(values[(j+w) % p], values[j]+c)
    return values


def check_costs():
    checked = 0
    for prime in (2, 3, 5, 7):
        for weights in combinations_with_replacement(range(1, prime), 3):
            for costs in product(range(7), repeat=3):
                h = minima(weights, costs, prime)
                lowered = tuple(h[w] for w in weights)
                assert minima(weights, lowered, prime) == h
                if 0 in costs:
                    assert not any(h)
                for i, (w, c) in enumerate(zip(weights, costs)):
                    if c > h[w]:
                        # No minimizing monomial uses this coordinate.
                        assert all(h[(j-w) % prime]+c > h[j]
                                   for j in range(prime))
                checked += 1
    print("Character cost vectors:", checked)


def resolve(exponents):
    """Opposite-pair subdivisions in one monomial chart.

    A chart is represented by its coordinate divisor indices. The family of
    maximal charts tracks precisely which divisors can meet after a blow-up.
    """
    coeff = list(exponents)
    charts = {frozenset(range(len(coeff)))}
    count = 0
    while True:
        candidates = {(max(abs(coeff[i]), abs(coeff[j])),
                        min(abs(coeff[i]), abs(coeff[j])), i, j)
                       for chart in charts
                       for i, j in combinations(sorted(chart), 2)
                       if coeff[i]*coeff[j] < 0}
        if not candidates:
            break
        _, _, i, j = max(candidates)
        new = len(coeff)
        coeff.append(coeff[i]+coeff[j])
        next_charts = set()
        for chart in charts:
            if i in chart and j in chart:
                next_charts.add((chart-{i}) | {new})
                next_charts.add((chart-{j}) | {new})
            else:
                next_charts.add(chart)
        count += 1
        charts = next_charts
    for chart in charts:
        local = [coeff[i] for i in chart]
        assert min(local) >= 0 or max(local) <= 0
        assert gcd(*local) == gcd(*exponents)
    return count, len(charts)


def check_binomials():
    tested, max_steps, max_charts = 0, 0, 0
    for p in (2, 3, 5, 7):
        for n in (1, 2, 3):
            for terms in combinations_with_replacement(range(1, p+1), n):
                steps, charts = resolve((p,)+tuple(-i for i in terms))
                tested += 1
                max_steps = max(max_steps, steps)
                max_charts = max(max_charts, charts)
    print("Kummer charts:", tested, "maximum steps:", max_steps,
          "maximum output charts:", max_charts)


def full_rank(rows, p):
    rows = [list(r) for r in rows]
    start = 0
    for col in range(len(rows[0])):
        pivot = next((i for i in range(start, len(rows))
                      if rows[i][col] % p), None)
        if pivot is None:
            continue
        rows[start], rows[pivot] = rows[pivot], rows[start]
        for j in range(start+1, len(rows)):
            c = rows[j][col]*pow(rows[start][col], -1, p)
            rows[j] = [(x-c*y) % p for x, y in zip(rows[j], rows[start])]
        start += 1
        if start == len(rows):
            return True
    return False


def check_double():
    total = 0
    for p, d in ((2, 1), (2, 2), (2, 3), (3, 1), (3, 2), (5, 2)):
        columns = 2*d-1
        found = 0
        for rows in product(product(range(p), repeat=columns), repeat=d):
            found += full_rank(rows, p)
            total += 1
        assert found == prod(p**columns-p**i for i in range(d))
        # Universal point of t^2=b*t+c and the other root b-s.
        for b, s in product(range(p), repeat=2):
            c, rho = (s*s-b*s) % p, (b-2*s) % p
            assert (b-rho-2*s) % p == 0
            assert ((s+rho)**2-b*(s+rho)-c) % p == 0
    print("Divided double-point jet matrices:", total)


if __name__ == "__main__":
    check_newton()
    check_costs()
    check_binomials()
    check_double()

