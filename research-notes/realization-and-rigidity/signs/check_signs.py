"""Exact finite checks for the inverse Floquet group classification.

Integer bitsets are vectors in F_2^d and, separately, coefficients
of polynomials over F_2. Uses only Python's standard library.
"""
from functools import lru_cache


def rol(v, d):
    return ((v << 1) & ((1 << d)-1)) | (v >> (d-1))


def reflection(v, d, m=0):
    return sum(((v >> j) & 1) << ((-j-m) % d) for j in range(d))


@lru_cache(maxsize=150000)
def basis(words):
    """Canonical reduced rows, with pivots ordered highest first."""
    rows = []
    for v in words:
        for pivot in rows:
            if v & (1 << (pivot.bit_length()-1)):
                v ^= pivot
        if v:
            bit = 1 << (v.bit_length()-1)
            rows = sorted([u ^ v if u & bit else u for u in rows] + [v],
                          reverse=True)
    return tuple(rows)


def span(v, d):
    rows = []
    for _ in range(d):
        rows += [v, reflection(v, d)]
        v = rol(v, d)
    return basis(tuple(rows))


def minimum_costs(d):
    ordinary = {}
    exceptional = [{}, {}]

    def put(tab, k, cost):
        tab[k] = min(tab.get(k, 2*d), cost)

    for v in range(1 << d):
        k = span(v, d)
        put(ordinary, k, v.bit_count())
        for m in (0, 1):
            if reflection(v, d, m) != v:
                continue
            if any(((v >> j) & 1) and (2*j+m) % d == 0 for j in range(d)):
                continue
            put(exceptional[m], k, v.bit_count()//2)

    # Each invariant subspace spanned by one ordinary word needs to be
    # considered only once. There is at most one exceptional word per m.
    costs = {(): 0}
    for k, cost in ordinary.items():
        for current, value in list(costs.items()):
            put(costs, basis(current+k), value+cost)
    for table in exceptional:
        prev, costs = costs, {}
        for k, cost in table.items():
            for current, value in prev.items():
                put(costs, basis(current+k), value+cost)
    costs[()] = 1
    return costs


def divides(v, modulus):
    while modulus.bit_length() >= v.bit_length():
        modulus ^= v << (modulus.bit_length()-v.bit_length())
    return modulus == 0


def divisor_spans(d):
    """Independent enumeration by reciprocal divisors of x^d+1."""
    spaces = set()
    for v in range(1, (1 << (d+1)), 2):
        if not divides(v, (1 << d)+1):
            continue
        if bin(v)[2:] != bin(v)[:1:-1]:
            continue
        spaces.add(basis(tuple(v << j for j in range(d+1-v.bit_length()))))
    return spaces


def real_signs(d, indices):
    """One height, gaps d*k for k in indices, from strip generators."""
    masks = []
    for m in range(2*d):
        v = 0
        for n in (d*k for k in indices):
            if (n-m) % 2:
                continue
            assert ((n-m)//2) % d == ((-n-m)//2) % d
            v ^= 1 << (((n-m)//2) % d)
        masks.append(v)
    return basis(tuple(masks))


if __name__ == "__main__":
    print('d  spaces  largest minimum genus  count of spaces by minimum genus')
    checked = 0
    for d in range(1, 15):
        cost = minimum_costs(d)
        assert set(cost) == divisor_spans(d)
        full = span(1, d)
        assert cost[full] == cost[()] == 1
        assert cost[span((1 << d)-1, d)] == (d if d % 2 else d//2)
        if d > 1:
            assert cost[span(3, d)] == 1
        max_cost = d if d % 2 else d//2
        assert max(cost.values()) == max_cost
        if d > 2:
            for space, minimum in cost.items():
                extremal = space == span((1 << d)-1, d)
                if d % 4 == 2:
                    mask = (1 << (d//2))-1
                    proj = basis(tuple((v & mask) ^ (v >> (d//2)) for v in space))
                    extremal = extremal or proj == (mask,)
                assert (minimum == max_cost) == extremal
        real = {(), full}
        if d % 2 == 0:
            real.add(span(1 | (1 << (d//2)), d))
        sample = set()
        for subset in range(1 << 8):
            sample.add(real_signs(d, [k+1 for k in range(8) if subset & (1 << k)]))
            checked += 1
        assert sample == real
        values = list(cost.values())
        print(f'{d:2}  {len(cost):4}  {max(values):5}   ',
              [values.count(j) for j in range(1, max(values)+1)])
    print('Single-height parity patterns checked:', checked)
