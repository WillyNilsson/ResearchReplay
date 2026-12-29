#!/usr/bin/env python3
"""Verify the flagged erasure family and binary error estimates."""
if not __debug__:
    raise SystemExit("Run with assertions enabled.")
from fractions import Fraction as Q
import numpy as np

rng = np.random.default_rng(582103)


def herm(n):
    z = rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n))
    return z + z.conj().T


def ok(x, y):
    np.testing.assert_allclose(x, y, atol=2e-8, rtol=2e-8)


def pt(g, h):
    return np.einsum("abcb->ac", g.reshape(h, h, h, h))


def plus(x):
    w, V = np.linalg.eigh(x)
    return (V * np.maximum(w, 0)) @ V.conj().T


def pos(x):
    w, V = np.linalg.eigh(x)
    return (V * (w > 1e-10)) @ V.conj().T


def tnorm(x):
    return np.abs(np.linalg.eigvalsh(x)).sum()


def test(h, p):
    g = Q(1, p)
    a = (h * h - g) / (h * h - 1)
    e = 1 / (1 / (h * h * g) + (1 - Q(1, h * h)) / a)
    assert 0 < g <= e <= 1 and e / g < h * h
    g, a, e = map(float, (g, a, e))
    v = np.eye(h).reshape(-1) / np.sqrt(h)
    P = np.outer(v, v)
    I = np.eye(h * h)
    G = (g * P + a * (I - P)) / h
    ok(pt(G, h), np.eye(h))
    ok(np.linalg.eigvalsh(G - g * I / h)[0], 0)
    B = G - e * I / h
    ok(pt(B @ np.linalg.solve(G, B), h), (1 - e) * np.eye(h))
    U = np.sqrt(g / h) * P + np.sqrt(a / h) * (I - P)
    for r in (1, 2, 3):
        X = herm(h * r)
        Z = np.einsum("aiaj->ij", X.reshape(h, r, h, r))
        F = np.kron(np.eye(h * h), pos(Z))

        def lift(A):
            return (
                np.kron(A, np.eye(h))
                .reshape(h, r, h, h, r, h)
                .transpose(0, 2, 1, 3, 5, 4)
                .reshape(r * h * h, r * h * h)
            )

        A = np.kron(U, np.eye(r))
        C = np.kron(np.linalg.solve(U, B), np.eye(r))
        Y = A @ lift(X) @ A
        assert tnorm(Y) + 1e-8 >= e * tnorm(X) + (1 - e) * tnorm(Z)

        def root(A):
            w, V = np.linalg.eigh(A)
            return (V * np.sqrt(np.maximum(w, 0.0))) @ V.conj().T

        L = lift(root(X))
        R = lift(root(-X))
        left = (A - C @ (np.eye(h * h * r) - F)) @ L
        right = (A - C @ F) @ R
        ok(left.conj().T @ right, 0)
        E = pos(left @ left.conj().T)
        err = (
            np.linalg.norm((np.eye(h * h * r) - E) @ A @ L) ** 2
            + np.linalg.norm(E @ A @ R) ** 2
        )
        assert 2 * err <= (1 - e) * (tnorm(X) - tnorm(Z)) + 2e-7
    return e / g


if __name__ == "__main__":
    for h in (2, 3, 4, 5):
        seq = [test(h, p) for p in (2, 5, 10, 100, 1000)]
        assert all(x < y for x, y in zip(seq, seq[1:]))
    print("20 inverse filters and 60 joint effect, error and trace norm tests passed.")
