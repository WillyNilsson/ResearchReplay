#!/usr/bin/env python3
"""Check the two-vector criterion, hyperplane examples and dimension counts.

The norm below uses the kernel coordinates of Theorem 'The Petz converse'.
Independent direct spectral projections are computed for smaller dimensions.
"""
if not __debug__:
    raise SystemExit("Run with assertions enabled.")
import numpy as np
from itertools import combinations

rng = np.random.default_rng(202612291)


def adj(a):
    return a.conj().T


def body(size):
    return rng.normal(size=size) + 1j * rng.normal(size=size)


def null(a):
    s, v = np.linalg.svd(a, full_matrices=True)[1:]
    return adj(v)[:, sum(s > 1e-10) :]


def norm(a):
    return np.linalg.norm(a, 2) if min(a.shape) > 0 else 0.0


def value(x, y):
    # The lift of x has weight c, the extra term along y has weight d.
    m = x.shape[1]
    return norm(adj(null(np.column_stack((x, y)))[:m]) @ null(y))


def close(a, b, eps=1e-8):
    np.testing.assert_allclose(a, b, atol=eps, rtol=eps)


def hyperplane(h, m):
    phi = np.eye(h, m).reshape(-1) / np.sqrt(m)
    P = np.diag([1.0] * m + [0.0] * (h - m))
    G = (m / (m * m - 1)) * (np.kron(P, np.eye(m)) - np.outer(phi, phi)) + np.kron(
        np.eye(h) - P, np.eye(m)
    ) / m
    close(np.einsum("abcb->ac", G.reshape(h, m, h, m)), np.eye(h))
    close(np.linalg.eigvalsh(G)[0], 0)
    assert np.linalg.matrix_rank(G) == h * m - 1
    assert np.linalg.matrix_rank(phi.reshape(h, m)) == m
    return phi, G


def ktest(h, m, r, G):
    z = np.linalg.qr(body((h * r, 2)))[0]
    x, y = z.T
    X = x.reshape(h, r)[:m].T / np.sqrt(m)
    Y = y.reshape(h, r)[:m].T / np.sqrt(m)
    u = value(X, Y)
    # Use a channel with the same Choi support, weights as in the example.
    w, V = np.linalg.eigh(G)
    d = h * m - 1
    D = (
        np.kron(V[:, 1:] * np.sqrt(w[1:]), np.eye(r))
        .reshape(h, m, r, d * r)
        .transpose(0, 2, 1, 3)
        .reshape(h * r * m, d * r)
    )

    def S(M):
        return adj(D) @ np.kron(M, np.eye(m)) @ D

    def E(B):
        return null(S(np.eye(h * r) - B @ adj(B)))

    ey = E(y[:, None])
    exy = E(z)
    v = norm(adj(exy) @ S(np.outer(x, y.conj())) @ ey)
    assert w[1] * u - 1e-8 <= v <= w[-1] * u + 1e-8
    if r >= m:
        close(v, 0)
    if 2 * r < m:
        close(u, 1)
    if 2 * r == m == h:
        assert u >= 1 / np.sqrt(1 + r) - 1e-8


def vanishing(h, m, r):
    k = m - r
    assert 0 < k <= r and (k < r or h > m)
    results = []
    for eps in [0.2, 0.02, 0.002, 0.0002]:
        y = np.zeros((r, h))
        x = np.zeros_like(y)
        y[:, :r] = eps * np.eye(r)
        if k < r:
            y[0, 0] = 1
            x[1 : k + 1, r:m] = np.eye(k)
        else:
            y[0, m] = 1
            x[:, r:m] = np.eye(r)
        x /= np.linalg.norm(x)
        y /= np.linalg.norm(y)
        close(np.vdot(x, y), 0)
        got = value(x[:, :m], y[:, :m])
        # Exact value from the single nonzero angle on these supports.
        theory = 1 / np.hypot(1, 1 / (np.sqrt(k) * y[-1, r - 1]))
        close(got, theory)
        results.append(got)
    assert np.all(np.diff(results) < 0) and results[-1] < 0.002


def span_test(h, r):
    # Span the extremal hyperplane by products x tensor b with x dot b = 0.
    m = r + 1
    vectors = []
    for i in range(h):
        for j in range(m):
            if i != j:
                vectors.append(np.kron(np.eye(h)[i], np.eye(m)[j]))
    for j in range(1, m):
        vectors.append(
            np.kron(np.eye(h)[0] + np.eye(h)[j], np.eye(m)[0] - np.eye(m)[j])
        )
    phi, _ = hyperplane(h, m)
    close(np.stack(vectors) @ phi, 0)
    assert np.linalg.matrix_rank(np.stack(vectors)) == h * (r + 1) - 1
    for dims in range(1, h + 1):
        for cols in combinations(range(h), dims):
            L = m - len(set(cols).intersection(range(m)))
            assert L >= max(0, m - dims)
            if dims == h:
                assert L == 0


if __name__ == "__main__":
    spectral = 0
    limits = 0
    spans = 0
    for h in range(2, 8):
        for r in range(1, h):
            span_test(h, r)
            spans += 1
        for m in range(2, h + 1):
            phi, G = hyperplane(h, m)
            for r in range(1, m + 1):
                if h <= 4:
                    for _ in range(2):
                        ktest(h, m, r, G)
                        spectral += 1
                if r < m and (2 * r > m or 2 * r == m < h):
                    vanishing(h, m, r)
                    limits += 1
    print(
        spectral,
        "direct two-vector comparisons,",
        limits,
        "vanishing families,",
        spans,
        "extremal spans passed.",
    )
