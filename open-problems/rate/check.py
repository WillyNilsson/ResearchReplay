"""Finite sanity checks for the palette geometry and density recursion in rate.tex.

The real-parameter estimates are proved in the manuscript. This script samples
all integer points of small planar and spatial grids, including wall endpoints.
It needs only the Python standard library.
"""
if not __debug__:
    raise RuntimeError("Run without -O so that all exact checks are enabled.")

from fractions import Fraction
from itertools import product


def encoded_piece(point, group, B):
    """Use h=1, side length 4B and shifted coordinates 4g."""
    side = 4*B
    for axis, coord in enumerate(point):
        quotient, residue = divmod(coord - 4*group, side)
        if min(residue, side-residue) <= 1:
            wall = quotient + int(residue == side-1)
            other = tuple(x // side for j, x in enumerate(point) if j != axis)
            palette = ('wall', axis, tuple(j % 2 for j in other))
            return palette, (group, axis, wall, other)
    return ('inner', group), tuple((x-4*group) // side for x in point)


def geometry_check(d, B):
    n = 0
    side = 4*B
    # This includes the upper endpoint of each grid cell, negative wall
    # indices and both parities in all transverse coordinates.
    for point in product(range(-1, side+2), repeat=d):
        palette_to_piece = {}
        for neighbor_delta in product((-1, 0), repeat=d):
            y = tuple(x+t for x, t in zip(point, neighbor_delta))
            for g in range(B):
                palette, piece = encoded_piece(y, g, B)
                assert palette_to_piece.setdefault(palette, piece) == piece
                n += 1
    print('dimension', d, 'groups', B, 'encodings checked', n)


def recurrence_check():
    # Bound in the termination argument, using the exact linear recurrence.
    for K in range(1, 75):
        value = Fraction(1)
        for j in range(1, K+1):
            t = Fraction(1, 2) + Fraction(1, 100*2**j)
            v = Fraction(1, 100*4**j)
            value = t*value + 2*v
        assert value*2**K < Fraction(21, 20)
    print('termination bound checked through K=74')


if __name__ == '__main__':
    recurrence_check()
    for B in (1, 2, 3, 10):
        geometry_check(2, B)
    geometry_check(3, 3)

