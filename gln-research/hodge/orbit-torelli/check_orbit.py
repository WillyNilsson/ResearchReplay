"""Finite checks for the orbit argument. Requires Python 3.10+ and assertions.

All coordinate pairs here are (x, 2y). We enumerate necessary numerical
conditions, with no inference about existence of exceptional sequences.
"""
from collections import Counter
from itertools import product


def difference(a, b):
    return a[0]-b[0], a[1]-b[1]


def minus_k(a, gap):
    return a[0]-2*gap, a[1]-4*gap


def zero_euler(delta):
    return delta[0] == -1 or delta[1] == -2


def lists(odd, bound):
    candidates = [(x, y) for x, y in product(range(-bound, bound+1),
                                             range(-2*bound, 2*bound+1))
                  if (y-odd*x) % 2 == 0 and zero_euler((x, y))]

    def extend(seq, options):
        yield seq
        for a in options:
            nxt = [b for b in options if zero_euler(difference(b, a))]
            yield from extend(seq + (a,), nxt)

    yield from extend(((0, 0),), candidates)


def rotations(seq):
    for _ in seq:
        origin = seq[0]
        yield tuple(difference(x, origin) for x in seq)
        seq = seq[1:] + (minus_k(origin, 1),)


def even(seq):
    edges = set()
    for i, j in product(range(len(seq)), repeat=2):
        delta = difference(seq[j], seq[i])
        for gap in range(int(i >= j), 1000):
            x, y = minus_k(delta, gap)
            assert x < 0 or y < 0
            if x < 0 and y < 0:
                break  # both coordinates decrease thereafter
            edges.add((i, j, gap))
        else:
            raise AssertionError("gap bound")
    reach = {(a, b) for a, b, _ in edges}
    for v in range(len(seq)):
        reach |= {(i, j) for i in range(len(seq)) for j in range(len(seq))
                  if (i, v) in reach and (v, j) in reach}
    cyclic = any(i == j for i, j in reach)
    if cyclic:
        assert len(seq) == 4
        assert edges == {(0, 1, 0), (1, 2, 0), (2, 3, 0), (3, 0, 1)}
        assert any(p in (((0, 0), (-1, 0), (-1, -2), (-2, -2)),
                         ((0, 0), (0, -2), (-1, -2), (-1, -4)))
                   for p in rotations(seq))
    return cyclic


def odd_form(seq):
    """Check all forward differences of a possible rotation."""
    for p in rotations(seq):
        ds = [difference(p[j], p[i]) for i in range(len(p))
              for j in range(i+1, len(p))]
        if len(p) == 2 and p[1][1] == -2 and p[1][0] >= 0:
            return ("pair", p[1][0])
        if all(d == (0, -2) or (d[0] == -1 and d[1] >= -3) for d in ds):
            for d in ds:
                for a in range(1, 7):
                    x, y = d[0]+2*a, d[1]+4*a
                    assert 0 < x <= y
            return ("other", 0)
    raise AssertionError(seq)


def check_numerics(bound=50):
    for odd in (0, 1):
        histogram = Counter()
        for seq in lists(odd, bound):
            assert 1 <= len(seq) <= 4
            if odd:
                kind, u = odd_form(seq)
                if kind == "pair":
                    for r in range(1, 2*bound+2, 2):
                        if u > r:
                            # chi(K+D-C)>0, and x(C-D)<0.
                            assert (u+1-r) % 2 == 0 and u+1-r > 0
                            assert r-u < 0
                            continue
                        assert u <= r-1
                        for a in range(1, 16):
                            twice_intersection = 2*(2*a-1)*r-u-2*a
                            assert twice_intersection >= 2*(a-1)
            else:
                kind = "staircase" if even(seq) else "acyclic"
            histogram[len(seq), kind] += 1
        print("odd" if odd else "even", sum(histogram.values()),
              sorted(histogram.items()))


def differential(word):
    # The entries are the costs p_i-1 in travel order. Retain the block
    # widths so two different arrows of the same degree stay distinct.
    s = 0
    for a in range(len(word)-1):
        p, w = word[a]
        q, u = word[a+1]
        s += p
        yield (-1)**s, word[:a]+((p+q+1, w+u),)+word[a+2:]


def check_signs():
    count = 0
    for length in range(3, 10):
        for parities in product(range(2), repeat=length):
            second = Counter()
            for s, d in differential(tuple((p, 1) for p in parities)):
                for t, dd in differential(d):
                    second[dd] += s*t
            assert not any(second.values())
            count += 1
    print("Bar sign words:", count)


def check_cuts():
    # Order the slots by time and then decreasing label. A bit records
    # selection of a slot. The two cuts control different coordinates.
    incidences = 0
    for periods, labels in ((6, 2), (4, 3), (3, 4), (7, 1)):
        times = tuple(j for j in range(1, periods+1) for _ in range(labels))
        slots = range(len(times))

        def ends(mask):
            marked = [j for i, j in enumerate(times) if mask & (1 << i)]
            return (marked[0], periods-marked[-1]) if marked else (periods, periods)

        pairs = [ends(m) for m in range(1 << len(times))]
        for m, (j, b) in enumerate(pairs):
            for i in slots:
                if not m & (1 << i):
                    jj, bb = pairs[m | (1 << i)]
                    assert jj <= j and bb <= b
                    incidences += 1
        for a in range(1, periods-1):
            for k in range(1, periods-a):
                left = (1 << (labels*a))-1
                right = (1 << (labels*(a+k)))-1
                for m, (j, b) in enumerate(pairs):
                    two = bool(m & left and m & ~right)
                    assert two == (j <= a and periods-b > a+k)
                    if two:
                        assert periods-b-j > k
    print("Single insertions checked:", incidences)


if __name__ == "__main__":
    check_signs()
    check_cuts()
    check_numerics()
