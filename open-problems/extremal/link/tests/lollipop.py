"""Finite-size checks on the actual unweighted lollipop.
Compare the forward binary equations with backward coalescence.
Graph K_a has bulk of a-1 interchangeable vertices and attachment 0.
The L fresh vertices are 1,...,L. Every directed edge rings at rate one.
"""

from math import comb

import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.linalg import spsolve


def voter_moves(c, mask, d, length):
    """Number of bulk ones and explicit bits at 0,...,L."""
    bit = mask & 1
    yield c + 1, mask, (d - c) * (c + bit)
    yield c - 1, mask, c * (d - c + 1 - bit)
    yield c, mask ^ 1, d - c if bit else c
    for j in range(length):
        if (mask >> j) & 3 in (1, 2):
            yield c, mask ^ (1 << j), 1
            yield c, mask ^ (2 << j), 1


def walker_moves(c, mask, d, length):
    """Number of bulk paths and explicit occupancy at 0,...,L."""
    yield c - 1, mask, c * (c - 1)
    yield c - 1, mask | 1, c
    if mask & 1:
        yield c + 1, mask ^ 1, d - c
        yield c, mask ^ 1, c
    for j in range(length + 1):
        if mask & (1 << j):
            for i in (j - 1, j + 1):
                if 0 <= i <= length:
                    yield c, (mask ^ (1 << j)) | (1 << i), 1


def solve(a, length, forward):
    count = a + length
    d = a - 1
    pop = count // 2
    moves = voter_moves if forward else walker_moves
    states = {
        (c, mask): c + mask.bit_count()
        for mask in range(1 << (length + 1))
        for c in range(a)
    }
    transient = {
        s: k for s, k in states.items() if (0 < k < count if forward else k > 1)
    }
    ids = {s: i for i, s in enumerate(transient)}
    x, y, z = [], [], []
    binary = []
    for (c, mask), i in ids.items():
        total = 0
        for e, target, rate in moves(c, mask, d, length):
            if not rate:
                continue
            if (e, target) not in states or rate < 0:
                raise RuntimeError("invalid transition")
            total += rate
            if (e, target) in ids:
                x.append(i)
                y.append(ids[e, target])
                z.append(-rate)
        x.append(i)
        y.append(i)
        z.append(total)
        k = transient[c, mask]
        binary.append(1 - (comb(pop, k) + comb(count - pop, k)) / comb(count, k))
    generator = coo_matrix((np.array(z, dtype=float), (x, y))).tocsc()
    factor = (a * (a - 1) + 2 * length) / count**4
    if forward:
        times = spsolve(generator, np.ones(len(ids)))
        return (
            factor
            * sum(
                comb(d, c) * times[i]
                for (c, mask), i in ids.items()
                if transient[c, mask] == pop
            )
            / comb(count, pop)
        )
    times = spsolve(generator, np.column_stack((binary, np.ones(len(ids)))))
    return factor * times[ids[d, (1 << (length + 1)) - 1]]


if __name__ == "__main__":
    print("N clique path   balanced/N^4   distinct/N^4   binary discrepancy")
    for n in (6, 9, 12, 15, 18):
        for a in range((56 * n) // 100 - 1, (56 * n) // 100 + 3):
            binary, distinct = solve(a, n - a, False)
            diff = abs(solve(a, n - a, True) - binary)
            if not diff < 5e-12:
                raise ArithmeticError("forward and backward equations disagree")
            print(
                "%2d %4d %5d %15.10f %14.10f %14.3g"
                % (n, a, n - a, binary, distinct, diff),
                flush=True,
            )
