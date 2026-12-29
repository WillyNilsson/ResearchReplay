#!/usr/bin/env python3
"""Finite checks for the conditional expansion formula. Requires NumPy."""
import os

for variable in (
    "OPENBLAS_NUM_THREADS",
    "MKL_NUM_THREADS",
    "VECLIB_MAXIMUM_THREADS",
    "OMP_NUM_THREADS",
):
    os.environ[variable] = "1"
from fractions import Fraction as Q
import numpy as np

if not __debug__:
    raise SystemExit("Run with assertions enabled.")
rng = np.random.default_rng(20261230)
eye, kron, tr = np.eye, np.kron, np.trace


def adj(x):
    return x.conj().T


def close(x, y):
    np.testing.assert_allclose(x, y, atol=2e-8, rtol=2e-8)


def op(x, f):
    w, u = np.linalg.eigh((x + adj(x)) / 2)
    return (u * f(w)) @ adj(u)


def positive(x):
    close(x, adj(x))
    assert np.linalg.eigvalsh(x).min() > -1e-8


def gram(h):
    x = rng.normal(size=(h, h)) + 1j * rng.normal(size=(h, h))
    return adj(x) @ x + eye(h)


def join(seq):
    n = sum(len(x) for x in seq)
    y = np.zeros((n, n), complex)
    k = 0
    for x in seq:
        y[k : k + len(x), k : k + len(x)] = x
        k += len(x)
    return y


def trB(a, d):
    h = len(a) // d
    return np.trace(a.reshape(h, d, h, d), axis1=1, axis2=3)


def trA(a, h):
    d = len(a) // h
    return np.trace(a.reshape(h, d, h, d), axis1=0, axis2=2)


def herm_norm(x):
    return abs(np.linalg.eigvalsh(x)).sum()


def invertroot(x):
    return op(x, lambda w: 1 / np.sqrt(w))


# For S=(1-p) id + p R the orthogonal states from X and -X on distinct flags
# have reference distance equal to their output distance.
for j in range(1, 100):
    p = Q(j, 100)
    t = p / (2 - p)
    v = (1 - p) + p * (1 - t) / 2
    w = -(1 - p) * t + p * (1 - t) / 2
    assert w == 0 and v == 1 - t
    assert (abs(v) + abs(w)) / (1 + t) == abs(1 - t) / (1 + t) < 1
print("99 exact failures of the proposed reverse Doeblin bound")
count = 0
for D in range(2, 42):
    for j in range(1, 51):
        a = Q(j, 50 * (D - 1))
        g = 1 - (D - 1) * a
        e = (1 + a) * g / (g + 2 * a)
        beta = (1 + a) * g / (g + a)
        assert 0 <= g <= e <= beta <= 1 and beta <= D * g
        if g:
            assert beta * ((D - 1) / (1 + a) + 1 / g) == D
        count += int((2 * D - 5) * a > 1)
print(
    "2000 exact block comparisons, including",
    count,
    "outside the earlier sufficient range",
)


def bounds(G, rho, sigma):
    h = len(rho)
    d = len(sigma)
    inv = np.linalg.inv(G)
    K = trA(kron(rho, eye(d)) @ inv, h)
    U = tr(np.linalg.inv(K)).real
    W = kron(eye(h), sigma)
    L = 1 / np.linalg.eigvalsh(trB(W @ inv @ W, d)).max()
    assert 0 < L <= U + 1e-9 and U < 1 + 1e-9
    D = L * W
    Q0 = D @ inv @ D
    positive(np.block([[G, D], [D, Q0]]))
    positive(L * eye(h) - trB(Q0, d))
    # Lift the rank-one acceptance test for a purification of rho.
    V = kron(op(rho, np.sqrt).reshape(-1, 1), eye(d))
    B = (
        kron(G, eye(h))
        .reshape(h, d, h, h, d, h)
        .transpose(0, 2, 1, 3, 5, 4)
        .reshape(h * h * d, h * h * d)
    )
    close(adj(V) @ np.linalg.solve(B, V), K)
    C = V @ np.linalg.inv(K) @ adj(V)
    positive(B - C)
    close(trB(C, d), U * trB(V @ adj(V), d) / d)
    return L, U


def block(ds, a):
    h = sum(ds)
    D = sum(x * x for x in ds)
    s = np.diag(np.repeat(ds, ds) / D)
    M = np.zeros((h * h, h * h))
    i = 0
    for x in ds:
        diag = np.zeros(h)
        diag[i : i + x] = 1
        z = np.diag(diag).reshape(-1, 1)
        M += z @ z.T
        i += x
    G = (1 + a) * kron(eye(h), s) - a * M
    g = 1 - (D - 1) * a
    val = (1 + a) * g / (g + a)
    close(bounds(G, s, s), [val, val])
    return G, s, val


blocks = [
    block(ds, t / (sum(x * x for x in ds) - 1))
    for ds in ([1, 1], [2], [3], [2, 1], [1, 1, 1, 1, 1, 1], [3, 2])
    for t in (0.15, 0.65, 0.95)
]
for x in [0, 1, 3, 5]:
    G, s, b = blocks[x]
    for y in [0, 3, 4, 5]:
        H, t, c = blocks[y]
        u, v = len(s), len(t)
        A = (
            kron(G, H)
            .reshape(u, u, v, v, u, u, v, v)
            .transpose(0, 2, 1, 3, 4, 6, 5, 7)
            .reshape((u * v) ** 2, (u * v) ** 2)
        )
        close(bounds(A, kron(s, t), kron(s, t)), [b * c, b * c])
print("18 matched primal and dual block values, 16 product values")


def experiment(ds, d, r):
    h = sum(ds)

    # Construct genuinely complex Choi matrices for N with N = N E.
    def random_block(x):
        W = gram(x * d)
        L = kron(invertroot(trB(W, d)), eye(d))
        return L @ W @ L

    J = join([random_block(x) for x in ds])
    G = J.T
    close(trB(G, d), eye(h))
    rho = gram(h)
    rho /= tr(rho)
    sig = gram(d)
    sig /= tr(sig)
    e, _ = bounds(G, rho, sig)
    D = e * kron(eye(h), sig)
    T = op(J, np.sqrt)
    # Compare against a direct Stinespring calculation with all environment coherences.
    direct = sum(
        T.reshape(h, d, h * d)[:, j, :].T @ rho @ T.reshape(h, d, h * d)[:, j, :].conj()
        for j in range(d)
    )
    close(direct, T.T @ kron(rho, eye(d)) @ T.T)
    A = kron(G, eye(r))
    root = op(A, np.sqrt)
    adjust = invertroot(A) @ (A - kron(D, eye(r)))
    X = gram(h * r) - gram(h * r)
    F = []
    label = 0.0
    offset = 0
    for x in ds:
        Z = trA(X[offset : offset + x * r, offset : offset + x * r], x)
        offset += x * r
        F.append(kron(eye(x), op(Z, lambda w: w > 0)))
        label += herm_norm(Z)
    F = join(F)

    def lift(x):
        return (
            kron(x, eye(d))
            .reshape(h, r, d, h, r, d)
            .transpose(0, 2, 1, 3, 5, 4)
            .reshape(A.shape)
        )

    F = lift(F)
    I = eye(len(F))
    close(F @ A, A @ F)
    L = lift(op(X, lambda w: np.sqrt(np.maximum(w, 0))))
    R = lift(op(X, lambda w: np.sqrt(np.maximum(-w, 0))))
    P = root @ L
    M = root @ R
    B = P - adjust @ (I - F) @ L
    C = M - adjust @ F @ R
    close(adj(B) @ C, np.zeros_like(B))
    err = np.linalg.norm(P - B) ** 2 + np.linalg.norm(M - C) ** 2
    full = herm_norm(X)
    assert 2 * err <= (1 - e) * (full - label) + 1e-8
    Y = P @ adj(P) - M @ adj(M)
    assert herm_norm(Y) >= e * full + (1 - e) * label - 1e-8


for ds in ([2], [3], [2, 1], [1, 1, 1]):
    for d in (2, 3):
        for r in (1, 2, 4):
            for _ in range(5):
                experiment(ds, d, r)
print(
    "120 complex Choi lifts, compressed tests, Stinespring formulas and error inequalities"
)
print("Finite checks passed. The general theorems use the written proofs.")
