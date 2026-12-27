"""Finite witness checks for Theorem 3. Run with Python 3 and assertions enabled."""
if not __debug__:
    raise RuntimeError("Run without -O so that all exact checks are enabled.")

from fractions import Fraction
from itertools import combinations

tau = Fraction(1, 100)
density_small = (1 - 2*tau) / 2
assert density_small == Fraction(49, 100)


def roots(occupied, j, middle, period=None):
    """Roots of a two-edge path with steps 1,j and prescribed root location."""
    def at(x):
        return x if period is None else x % period

    for u in occupied:
        for i in (-1, 1):
            if at(u+i) not in occupied:
                continue
            for k in (-j, j):
                if at(u+k) in occupied:
                    yield u if middle else at(u+i)


for row, j, middle in [('UVU.', 2, False), ('.U.UVU', 3, True)]:
    occupied = {i for i, symbol in enumerate(row) if symbol != '.'}
    root_set = set(roots(occupied, j, middle, len(row)))
    assert root_set == {i for i, symbol in enumerate(row) if symbol == 'V'}
    for triple in combinations([0, 1, j, j+1], 3):
        assert set(roots(triple, j, middle))
    value = (1-2*tau) * (row.count('U') + density_small*row.count('V')) / len(row)
    assert value > Fraction(56, 100)
    print(row, 'roots', sorted(root_set), 'lower bound', value, float(value))
