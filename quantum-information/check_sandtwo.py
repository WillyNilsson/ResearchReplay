#!/usr/bin/env python3
"""Check the pointwise and integrated two-sided estimate by compression."""
import os

for mod in [
    "OMP_NUM_THREADS",
    "OPENBLAS_NUM_THREADS",
    "MKL_NUM_THREADS",
    "VECLIB_MAXIMUM_THREADS",
]:
    os.environ[mod] = "1"
import numpy as np

if not __debug__:
    raise SystemExit("Run without -O.")
rng = np.random.default_rng(2771)


def adj(X):
    return X.conj().T


def rand(n):
    return rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n))


def check(a, b):
    np.testing.assert_allclose(a, b, rtol=4e-7, atol=2e-8)


def sample(h, r, mode):
    n = h * r
    I = np.eye(h)
    phi = np.eye(h).reshape(-1) / np.sqrt(h)
    U = (
        np.kron(np.eye(r), phi[:, None])
        .reshape(r, h, h, r)
        .transpose(1, 0, 2, 3)
        .reshape(n * h, r)
    )
    Q = np.linalg.qr(U, mode="complete")[0][:, r:]
    V = np.linalg.qr(rand(n))[0]
    if mode == 1:
        V = np.eye(n, dtype=complex)
    elif mode == 2:
        # Force two full Schmidt rank eigenvectors with disjoint supports.
        V[:, 0] = np.eye(h, r).reshape(-1)
        V[:, 1] = np.roll(np.eye(h, r), r, axis=0).reshape(-1)
        V = np.linalg.qr(V)[0]

    def lift(x):
        return adj(Q) @ np.kron(x, I) @ Q

    b = np.exp(rng.uniform(-6, 1, n))
    sigma = (V * b) @ adj(V)
    X = rand(n)
    Xhat = lift(X)
    x = adj(V) @ X @ V
    a, vec = np.linalg.eigh(lift(sigma))
    y = adj(vec) @ Xhat @ vec
    maps = [v.reshape(h, r).T for v in V.T]
    K = [I - np.linalg.pinv(m) @ m for m in maps]
    k = h - 2 * r
    z = np.array([[np.trace(ki @ kj).real - k for kj in K] for ki in K])
    assert z.min() > -1.0e-7
    f = np.maximum(1 - z, 0)
    for u in [0.01, 0.23, 0.5, 0.75, 0.99]:
        tij = (1 - u) * b[:, None] + u * b[None, :]
        measured = (abs(y) ** 2 / ((1 - u) * a[:, None] + u * a[None, :])).sum()
        bound = (
            (k + z) / tij
            + f * f / (b[None, :] + f * tij)
            + f * f / (b[:, None] + f * tij)
        )
        assert np.min(bound * tij) >= k + 0.5 - 1e-7
        assert measured >= (bound * abs(x) ** 2).sum() * (1 - 1.0e-7)
        j = rng.integers(n)
        d = 1 / tij[:, j]
        R = sum(v @ adj(v) * s for v, s in zip(maps, d))
        W = sum(v * s * xx for v, s, xx in zip(maps, d, x[:, j]))
        formula = np.trace(K[j]) * np.dot(d, abs(x[:, j]) ** 2) - np.trace(
            np.linalg.solve(R, W @ K[j] @ adj(W))
        )
        select = adj(Q) @ np.kron(V[:, j, None], K[j])
        check(lift(sigma) @ select, b[j] * select)
        actual = np.sum(
            abs(adj(vec) @ Xhat @ select) ** 2 / ((1 - u) * a[:, None] + u * b[j])
        )
        check(formula, actual)
    t = b[:, None] / b[None, :]
    gap = z + f * f / np.sqrt(1 + f) * (1 / np.sqrt(f + t) + 1 / np.sqrt(f + 1 / t))
    assert np.min(gap) >= 1 / np.sqrt(2) - 1e-8
    coeff = (abs(y) ** 2 / np.sqrt(a[:, None] * a[None, :])).sum()
    assert coeff >= (1 - 1e-7) * np.sum(
        (k + gap) * abs(x) ** 2 / np.sqrt(b[:, None] * b[None, :])
    )


if __name__ == "__main__":
    count = 0
    for h, r in ((2, 1), (3, 1), (4, 2), (5, 2), (6, 3)):
        for mode in range(3):
            for _ in range(4):
                sample(h, r, mode)
                count += 1
    print(
        count,
        "integrated order-two inequalities and",
        count * 5,
        "selected-column tests passed.",
    )
    print("Both generic and disjoint Schmidt supports were included.")
