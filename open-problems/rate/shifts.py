"""Finite discrete analogue of the shifted logarithmic grid in Section 6.

Tests the use of one common shift, handling of coincident scales and
averaging of truncated reciprocal distances by exact rational arithmetic.
The parameters here are for a discrete test. They do not purport to
specify the constants of the continuous theorem.
"""

from fractions import Fraction


def require(result):
    if not result:
        raise ArithmeticError("grid check failed")


def trial(points):
    count = len(points)
    gap = (2 * count - 1).bit_length()
    length = 16 * count * gap
    reciprocal = [Fraction(1, max(k, gap)) for k in range(length)]
    expected = count * sum(reciprocal) / length
    total = Fraction(0)
    bad = good = 0
    for shift in range(length):
        pieces = [divmod(t - shift, length) for t in points]
        offsets = [u for _, u in pieces]
        cost = sum(reciprocal[u] for u in offsets)
        total += cost
        if min(offsets) < gap:
            bad += 1
        elif cost <= 4 * expected:
            good += 1
            for point, (j, u) in zip(points, pieces):
                previous_cut = j * length + shift
                require(previous_cut + gap <= point < previous_cut + length)
                require(point - previous_cut == u)
    require(total == expected * length)
    require(bad <= count * gap)
    require(good * 2 >= length)
    return length, good


if __name__ == "__main__":
    for size in (1, 2, 4, 8, 16, 32):
        families = [
            [0] * size,
            list(range(size)),
            [(-1) ** i * i * i for i in range(size)],
            [13 * i - 250 for i in range(size)],
            [2**i - 1 for i in range(size)],
        ]
        data = [trial(points) for points in families]
        print(
            "scales", size,
            "shifts", data[0][0],
            "fewest good among five tests", min(t[1] for t in data)
        )
