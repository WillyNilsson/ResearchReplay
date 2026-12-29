#!/usr/bin/env python3
"""Small diagnostics for the strip, dual and weighted-channel identities."""
if not __debug__:
    raise SystemExit("Run with assertions enabled.")
import numpy as np

rng = np.random.default_rng(746471)


def adj(X):
    return X.conj().T


def powm(A, p):
    e, U = np.linalg.eigh(A)
    assert e[0] > 0
    return (U * (e**p)) @ adj(U)


def close(a, b):
    np.testing.assert_allclose(a, b, rtol=1e-7, atol=1e-8)


def density(n):
    U = rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n))
    P = U @ adj(U) + np.eye(n)
    return P / np.trace(P)


def rem(A, h, r):
    return np.einsum("iaib->ab", A.reshape(h, r, h, r))


def check(h, r, order):
    k = np.kron
    I = np.eye
    c = h / (h * h - 1)
    d = h * h - 1
    v = I(h).reshape(-1) / np.sqrt(h)
    _, V = np.linalg.eigh(I(h * h) - np.outer(v, v))
    Ks = [k(np.sqrt(c) * adj(V[:, 1:]) @ k(I(h), b[:, None]), I(r)) for b in I(h)]
    close(sum(adj(T) @ T for T in Ks), I(h * r))
    S = lambda X: sum(T @ X @ adj(T) for T in Ks)
    p = order
    a = 1 / p
    g = 1 - a
    R = density(h * r)
    M = density(h * r)
    A = [R, S(R), rem(R, h, r)]
    B = [M, S(M), rem(M, h, r)]
    D = [powm(y, -g / 2) @ x @ powm(y, -g / 2) for x, y in zip(A, B)]
    D = [x / (np.trace(powm(D[2], p)).real ** a) for x in D]
    Z = D[2]

    def T(j, z):
        W = powm(B[j], z / 2)
        H = powm(B[2], -z / 2)
        return W @ k(I([h, d, 1][j]), H @ powm(Z, p * z) @ H) @ W

    def Ws(z):
        return [powm(B[1], -z / 2) @ V @ powm(B[0], z / 2) for V in Ks]

    def K(z, X):
        return sum(W @ X @ adj(W) for W in Ws(z))

    U = [T(j, 0.5) for j in [0, 1, 2]]
    norm2 = lambda X: np.linalg.norm(X) ** 2
    close(norm2(U[2]), 1)
    close(K(g, D[0]), D[1])
    close(sum(adj(W) @ U[1] @ W for W in Ws(0.5)), U[0])
    low = c * (h - 2 * r + 1 / (1 + 2 * r))
    assert 1 - norm2(U[1]) + 1e-7 >= low * (1 - norm2(U[0]))

    def sumH(z):
        W = powm(U[1], 1 - z)
        H = powm(U[0], z)
        return sum(norm2(W @ V @ H) for V in Ws(1 - z))

    close(sumH(0.7j), norm2(U[1]))
    close(sumH(1 - 0.7j), norm2(U[0]))
    close(sumH(0.5), norm2(U[0]))
    close(sumH(a), np.trace(powm(U[1], 2 * g) @ K(g, powm(U[0], 2 * a))))
    assert sumH(0.9) <= 1 + 1e-8
    for j in [0, 1]:
        close(np.trace(T(j, g) @ D[j]), 1)
        close(
            np.trace(T(j, 0.5) @ powm(D[j], p / 2)),
            0.5
            * (
                norm2(U[j]) + norm2(powm(D[j], p / 2)) - norm2(U[j] - powm(D[j], p / 2))
            ),
        )
    Q = [np.trace(powm(X, p)).real for X in D]
    assert Q[0] + 1e-7 >= Q[1] and Q[1] + 1e-7 >= Q[2]
    return (Q[1] - 1) / (Q[0] - 1)


if __name__ == "__main__":
    data = [
        check(h, r, p)
        for h, r in [(2, 1), (4, 2), (5, 2)]
        for p in (1.1, 1.3, 1.6, 2.0, 2.7, 3.8, 5.1)
        for _ in range(2)
    ]
    print(
        len(data),
        "complex strip identity and comparison tests passed, minimum observed power ratio",
        format(min(data), ".7f"),
    )
