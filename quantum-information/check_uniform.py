#!/usr/bin/env python3
"""Check both ways of observing the three-label revival with equal priors."""
from fractions import Fraction as F
import numpy as np

if not __debug__:
    raise SystemExit("Run without -O.")
p1, p2, delta = F(16, 25), F(4, 5), F(3, 5)
b, d = p1 + p2, p2 - p1
df = F(5, 4) * ((1 + delta) * b / 2 - 1) - (delta**2 * b**2 - d**2) / (4 * delta * b)
assert df == -F(251, 13500)
assert (1 - p1) > (1 - p2) * (1 + delta)
assert (1 + delta) * min(p1, p2) > 1


def check(a, b):
    np.testing.assert_allclose(a, b, rtol=1e-10, atol=1e-10)


def nonnegative(m):
    assert np.linalg.eigvalsh(m).min() > -1e-12


def survival(t):
    return ((1 - 15 * (5 / 13) ** 2 / 16) / (1 - 15 * t * t / 16)) ** (4 / 3)


def alternatives(t):
    A, B = (1 + t) / 2, (1 - t) / 2
    off = float(delta) * np.sqrt(A * B)
    D = np.diag([A, B])
    J = np.array([[0, off], [off, 0]])
    return D + J, D - J, D


def opt(t):
    M, N, D = alternatives(t)
    nonnegative((1 - float(p1)) * D - (1 - float(p2)) * M)
    M = M * float(p1)
    N = N * float(p2)
    e, U = np.linalg.eigh(M - N)
    Y = (M + N + (U * abs(e)) @ U.T) / 2
    P = U[:, e > 0] @ U[:, e > 0].T
    for A in [M, N, D]:
        nonnegative(Y - A)
    check(np.trace(Y), np.trace(P @ M + (np.eye(2) - P) @ N))
    expected = (
        float(b) + np.sqrt(float(delta * b) ** 2 * (1 - t * t) + float(d) ** 2 * t * t)
    ) / 2
    check(expected, np.trace(Y))
    return (2 - float(p1) + survival(t) * (expected - 1)) / 3


def uniform4(t):
    M, N, D = alternatives(t)
    D = 7 * D / 21
    M = 5 * M / 21
    N = 5 * N / 21
    e, U = np.linalg.eigh(M - N)
    Y = (M + N + (U * abs(e)) @ U.T) / 2
    for A in [M, N, D]:
        nonnegative(Y - A)
    P = np.ones((2, 2)) / 2
    check(np.trace(Y), np.trace(P @ M + (np.eye(2) - P) @ N))
    v = 2 / 21 + 7 / 21 * (1 - survival(t)) + survival(t) * np.trace(Y)
    check(
        v,
        2 / 21
        + 17 / 21 * (7 / 17 + 3 / 17 * survival(t) * (np.sqrt(1 - t * t) - 2 / 3)),
    )
    return v


if __name__ == "__main__":
    V = np.eye(6)
    probe = np.stack(
        (
            np.sqrt(float(p1)) * V[0] + np.sqrt(float(1 - p1)) * V[5],
            np.sqrt(float(p2)) * V[2] + np.sqrt(float(1 - p2)) * V[1],
            V[4],
        )
    )
    check(probe @ probe.T, np.eye(3))
    # After the first basis measurement there is no coherence on the flag.
    for state in probe:
        mats = state.reshape(3, 2)
        assert np.all(mats[:, 0] * mats[:, 1] == 0)
    vals = [opt(c) for c in np.linspace(0.01, 0, 101)]
    other = [uniform4(c) for c in np.linspace(5 / 13, 0, 257)]
    assert min(np.diff(vals)) > 0 and min(np.diff(other)) > 0
    check(other[-1] - other[0], 17 / 21 * ((2329 / 2704) ** (4 / 3) - 10 / 13) / 17)
    print(
        "Three equal priors, exact final derivative, flag dominance and orthogonality passed."
    )
    print("101 qutrit-with-flag optima and 257 four-level fixed decoder optima passed.")
