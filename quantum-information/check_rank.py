#!/usr/bin/env python3
"""Check reciprocal direction bounds, support ranks, and the zero-order limit."""
import numpy as np

if not __debug__:
    raise SystemExit("Run without -O.")
rng = np.random.default_rng(202612)


def rand(*dims):
    return rng.normal(size=dims) + 1j * rng.normal(size=dims)


def adj(X):
    return X.conj().T


def ket(x):
    return np.outer(x, x.conj())


def power(X, t):
    e, U = np.linalg.eigh(X)
    assert min(e) > 0
    return (U * (e**t)) @ adj(U)


def check(a, b):
    np.testing.assert_allclose(a, b, rtol=1.0e-7, atol=2.0e-8)


def density(d):
    y = rand(d, d)
    t = y @ adj(y)
    return t / np.trace(t)


def reciprocal(q, t, n):
    L = t * np.eye(q) + (1 - t) * np.ones((q, q))
    V = np.linalg.qr(rand(q, q))[0] @ power(L, 0.5)
    check(adj(V) @ V, L)
    w = 1 / np.linalg.inv(L)[0, 0]
    chi = adj(np.linalg.inv(V)) * np.sqrt(w)
    check(np.diag(adj(chi) @ chi), 1)
    check(adj(V) @ chi, np.eye(q) * np.sqrt(w))
    e = np.sum(V, axis=1)
    e /= np.linalg.norm(e)
    check(abs(adj(V) @ e) ** 2, 1 - t + t / q)
    assert w >= t - 1e-8
    eta = [0.5 * density(n) + 0.5 * np.eye(n) / n for _ in range(q)]
    effects = [density(n) for _ in range(q)]
    norm = power(sum(effects), -0.5)
    effects = [norm @ X @ norm for X in effects]
    y = (1 - np.sqrt(1 - t)) / (1 + np.sqrt(1 - t))
    # A general feasible collection, scaled to saturation.
    trials = [density(n) for _ in range(q)]
    norm = np.linalg.eigvalsh(
        sum(np.kron(e, ket(v)) for e, v in zip(trials, V.T))
    ).max()
    T = [e / norm for e in trials]
    C = [(1 - t) * d @ np.linalg.inv(np.eye(n) - t * d) for d in T]
    assert np.linalg.eigvalsh(sum(C)).max() <= 1 + 1e-8
    for A, B in zip(T, C):
        assert np.linalg.eigvalsh(A - B).max() <= y + 1e-8
    G = 1 / np.sqrt(1 - t) - 1
    assert w > t
    check(t * (G - y), G * G / (1 + G))
    USD = [np.kron(X, ket(v)) for X, v in zip(effects, V.T)]
    T = sum(USD)
    assert np.linalg.eigvalsh(T).max() <= 1 + 1e-8
    check(
        (np.kron(np.eye(n), e[None, :].conj()) @ T @ np.kron(np.eye(n), e[:, None])),
        (1 - t + t / q) * np.eye(n),
    )
    laws = np.array(
        [
            [np.trace(Z @ np.kron(s, ket(c))).real for s, c in zip(eta, chi.T)]
            for Z in USD
        ]
    )
    check(laws, w * np.diag([np.trace(E @ s).real for E, s in zip(effects, eta)]))
    # For every label the nullspace of the sum of all other signals has the stated dimension.
    for i in range(q):
        R = sum(
            np.kron(s, ket(c)) for j, (s, c) in enumerate(zip(eta, chi.T)) if i != j
        )
        assert np.linalg.matrix_rank(R, tol=1e-9) == n * (q - 1)
        check(R @ USD[i], 0)


def ranks(j, q):
    states = []
    a = (j + 1) // 2
    for i in range(q):
        theta = 0.025 * (i + 1) / q
        X = np.vstack([np.eye(a), theta * np.eye(j - a, a)])
        T = X @ np.diag([1] + [0.0001] * (a - 1)) @ X.T
        states.append(T / T.trace())
    for i, s in enumerate(states):
        assert np.linalg.matrix_rank(s) == a
        for t in states[:i]:
            assert np.linalg.matrix_rank(s + t) == j
    assert (sum(states) / q)[0, 0] > 0.998
    # Test the one-sided derivative of the positive-rank Renyi score.
    p = rng.random(j) + 0.1
    p /= sum(p)

    def h(a):
        return np.log(np.sum(p**a)) / (1 - a)

    eps = 1e-5
    check((h(eps) - h(-eps)) / (2 * eps), np.log(j) + np.log(p).mean())


if __name__ == "__main__":
    n = 0
    for q in (2, 3, 4, 9, 16):
        for d in (1, 2, 4):
            for G in (0.005, 0.05, 0.22, 0.85):
                reciprocal(q, 1 - 1 / (1 + G) ** 2, d)
                n += 1
        for j in range(2, 9):
            ranks(j, q)
    print(n, "tag and measurement tests passed, with full support after common noise.")
    print(
        "Graph subspaces, posterior mixtures and Renyi limit passed in dimensions 2 through 8."
    )
