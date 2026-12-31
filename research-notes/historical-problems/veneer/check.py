"""Exact finite checks for the square dissection. Run with Python 3.8+.

The geometric lower bound and all-m argument are in veneer.pdf.
These checks cover the remaining integer rows of the fixed-point argument,
the example with 16 nails, and a sample of the staircase constructions.
"""

from itertools import product
from fractions import Fraction


def require(condition, message):
    if not condition:
        raise ValueError(message)


def check_rows():
    small = range(1, 9)
    triples = [(a, b, c) for a, b, c in product(small, repeat=3)
               if a < b and a*a + b*b == c*c]
    require(triples == [(3, 4, 5)], 'unexpected triple')
    vals = (-2, -1, 1, 2)
    rows = [(i, j, k) for i, j, k in product((1, 2), vals, vals)
            if 5*i == 3*j + 4*k]
    require(rows == [(1, -1, 2), (2, 2, 1)], 'unexpected signed row')
    r, s = rows
    require([2*x + 4*y for x, y in zip(r, s)] == [10, 6, 8], 'row identity')
    print('Fixed-point arithmetic passed.')


def connected(piece):
    queue = [next(iter(piece))]
    reached = set(queue)
    while queue:
        x, y = queue.pop()
        for cell in ((x+1, y), (x-1, y), (x, y+1), (x, y-1)):
            if cell in piece and cell not in reached:
                reached.add(cell)
                queue.append(cell)
    return reached == piece


def check_pieces(m):
    # Unit squares identified by their top left corners, positive y down.
    t = 2*m
    length = t*m
    b = length + t
    c = b + 1
    a = t + 1

    def rect(x0, x1, y0, y1):
        return set(product(range(x0, x1), range(y0, y1)))

    source = rect(0, c, 0, c)
    small = rect(length, c, length, c)
    stair = set()
    for i in range(m):
        stair.update(rect(b-2*i, c, i*t, (i+1)*t))
    strip = rect(0, length, b, c)
    fixed = source - (small | stair | strip)
    pieces = small, stair, strip, fixed
    require(sum(map(len, pieces)) == c*c, 'overlap or overhang in source')
    require(all(connected(p) for p in pieces), 'disconnected piece')
    moved = {(x-2, y+t) for x, y in stair}
    turned = {(b-1-(y-b), t+x) for x, y in strip}
    require(fixed | moved | turned == rect(0, b, 0, b), 'uncovered cell')
    require(len(fixed) + len(moved) + len(turned) == b*b, 'overlap')
    require(small == rect(length, length+a, length, length+a), 'small square')
    if m == 2:
        require((a, b, c) == (5, 12, 13), 'example side lengths')
        nails = list(product((Fraction(c*i, 5) for i in range(1, 5)), repeat=2))
        require(len(nails) == 16 and all(x.denominator > 1 and y.denominator > 1
                                        for x, y in nails), 'nail on grid')


if __name__ == '__main__':
    check_rows()
    for m in range(1, 13):
        check_pieces(m)
    print('Staircases m = 1 through 12 and the 16 nails passed.')
