"""Finite comparison path checks.

Numerically compare binary determinant integration against the full
annihilating subset chain. Compare the limiting series for distinct
labels against a discrete two-walk Dirichlet problem. The mesh spacing
is 1/L and the time scale L^2.
"""

import numpy as np
from scipy.integrate import quad
from scipy.linalg import eigh_tridiagonal
from scipy.sparse import coo_matrix
from scipy.sparse.linalg import spsolve

from continuum import all_labels, binary


def binary_determinant(L, a):
    """Integrate 1-W from the finite one-particle substochastic kernel."""
    diag = np.full(L, 2.0)
    diag[0] += 1 / a - 1
    eig, U = eigh_tridiagonal(diag, -np.ones(L - 1))
    eig *= L * L
    indices = np.arange(L + 2)
    sign = np.sign(indices[None, :] - indices[:, None])
    sign[0, -1] = sign[-1, 0] = 0
    harmonic = (np.arange(L) + a) / (L + a)
    adj = np.diag(np.ones(L), 1)
    adj[0, -1] += 1
    adj -= adj.T.copy()

    def survival(t):
        k = sum(eig * t < 42)
        if k == 0:
            return 0.0
        modes = U[:, :k]
        kernel = (modes * np.exp(-eig[:k] * t)) @ modes.T
        right = harmonic - kernel @ harmonic
        alive = kernel.sum(1)
        left = 1 - right - alive
        positions = np.column_stack((left, kernel, right))
        F = np.zeros((L + 1, L + 1))
        F[:-1, :-1] = positions @ sign @ positions.T
        F[:-1, -1] = alive
        F[-1, :-1] = -alive
        G = np.eye(L + 1) + 0.25 * F @ adj
        return 1 - np.sqrt(max(0.0, np.linalg.det(G)))

    return quad(
        survival, 0.0, 34 / eig[0], epsabs=1e-10, epsrel=1e-9, points=[0.001, 0.01, 0.1]
    )[0]


def binary_subsets(L, a):
    """Compute mean extinction directly from all nonempty subsets."""
    x, y, z = [], [], []
    for state in range(1, 1 << L):
        for j in range(L):
            if (state >> j) & 1:
                for i in (j - 1, j + 1):
                    rate = 1.0 / a if i == -1 else 1.0
                    target = state ^ (1 << j)
                    if 0 <= i < L:
                        target ^= 1 << i
                    if target:
                        x.append(state - 1)
                        y.append(target - 1)
                        z.append(-rate)
                    x.append(state - 1)
                    y.append(state - 1)
                    z.append(rate)
    size = (1 << L) - 1
    matrix = coo_matrix((z, (x, y)), (size, size)).tocsc()
    return spsolve(matrix, np.ones(size)).sum() / (size + 1) / L**2


def distinct_pairs(L, a):
    """Compute the maximal pair mean on the comparison path."""

    def idx(i, j):
        return (j - 1) * j // 2 + i

    x, y, z = [], [], []
    for i in range(L):
        for j in range(i + 1, L + 1):
            n = idx(i, j)
            rate = 0.0
            for u, v, s in (
                (i - 1, j, 1.0),
                (i + 1, j, 1.0 / a if i == 0 else 1.0),
                (i, j - 1, 1.0),
                (i, j + 1, 1.0),
            ):
                if u < 0 or v > L:
                    continue
                rate += s
                if v > u:
                    x.append(n)
                    y.append(idx(u, v))
                    z.append(-s)
            x.append(n)
            y.append(n)
            z.append(rate)
    matrix = coo_matrix((z, (x, y))).tocsc()
    return spsolve(matrix, np.ones(matrix.shape[0]))[idx(0, L)] / L**2


if __name__ == "__main__":
    deviations = [
        abs(binary_determinant(L, a) - binary_subsets(L, a))
        for L in range(1, 9)
        for a in (1.0, 1.5, 4.0, 7.0 * L)
    ]
    if not max(deviations) < 1e-8:
        raise ArithmeticError("binary means disagree")
    print(
        "Maximum disagreement among", len(deviations), "subset checks", max(deviations)
    )
    print("r L    binary path   series     distinct path  series")
    for r in (0.0, 0.3, 0.7, 1.0, 1.3, 1.5, 2.0, 5.0, 20.0):
        b, d = binary(r), all_labels(r)
        for L in (40, 120):
            a = max(1.0, r * L)
            print(
                "%.1f %3d %.10f %.10f %.10f %.10f"
                % (r, L, binary_determinant(L, a), b, distinct_pairs(L, a), d),
                flush=True,
            )
