#!/usr/bin/env python3
"""Checks for the crossed-signal construction. Python with NumPy, no downloads."""
import math
from fractions import Fraction as Q
import numpy as np

if not __debug__:
    raise SystemExit("Run with assertions enabled.")
seed = 9122903
rng = np.random.default_rng(seed)
eye, kron = np.eye, np.kron


def adj(X):
    return X.conj().T


def close(x, y, tol=2e-8):
    np.testing.assert_allclose(x, y, atol=tol, rtol=tol)


def random(n):
    return rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n))


def rand_hermitian(n, rank=None):
    if rank is None:
        rank = n
    U = np.linalg.qr(random(n))[0][:, :rank]
    scale = rng.choice([-1, 1], size=rank) * np.exp(rng.uniform(-2.5, 2.5, rank))
    return (U * scale) @ adj(U)


def sign_abs(X):
    e, U = np.linalg.eigh(X)
    return (U * np.where(e >= 0, 1, -1)) @ adj(U), (U * np.abs(e)) @ adj(U)


def norm(X):
    return np.abs(np.linalg.eigvalsh(X)).sum()


def kappa_r(delta, a, c):
    k = (1 - delta**2) ** (-0.5)
    mu = k * (2 - k)
    r = (
        math.exp(k * (c * c - a * a))
        if abs(mu) < 1e-10
        else ((1 - mu * a * a) / (1 - mu * c * c)) ** (1 / (2 - k))
    )
    return k, mu, r


def isometry(delta, a, c):
    _, _, r = kappa_r(delta, a, c)
    plus = math.sqrt((1 + c) / 2)
    minus = math.sqrt((1 - c) / 2)
    U = np.array([[plus, minus, 0], [plus, -minus, 0]])
    V = np.zeros((3, 6, 2))
    for i in [0, 1]:
        V[2, i, i] = math.sqrt(max(0, 1 - r))
        for j in [0, 1]:
            V[:, 2 + 2 * j + i, i] = U[j] * math.sqrt(
                r * (1 + (1 - 2 * (i ^ j)) * delta) / 2
            )
    W = V.reshape(18, 2)
    close(adj(W) @ W, eye(2))
    return W


def effects(W, H):
    m = len(H) // 2
    V = kron(W, eye(m))
    Y = (V @ H @ adj(V)).reshape(3, 6, m, 3, 6, m)
    signal = np.einsum("iabjac->ibjc", Y).reshape(3 * m, 3 * m)
    env = np.einsum("iabicd->abcd", Y).reshape(6 * m, 6 * m)
    close(np.trace(signal), np.trace(H))
    close(np.trace(env), np.trace(H))
    return signal, env


def random_checks():
    n = 0
    for m in (1, 2, 3, 5):
        d = 2 * m
        for delta in (0.15, 0.45, 0.6, 0.87, math.sqrt(0.75), 0.99):
            for _ in range(10):
                H = rand_hermitian(d)
                F, Y = sign_abs(H)
                a = math.sqrt(1 - delta**2)
                c = a * rng.uniform(0.1, 0.98)
                k, mu, r = kappa_r(delta, a, c)
                K = np.array([[1, c], [c, 1]])
                X = kron(np.array([[0, 1], [1, 0]]), eye(d))
                D = np.diag(
                    np.sqrt(1 + delta * np.kron([1, -1], np.repeat([1, -1], m)))
                )
                B = D @ kron(K, H) @ D
                W = D @ kron(K, Y) @ D
                B1 = D @ kron(np.array([[0, 1], [1, 0]]), H) @ D
                U, N = sign_abs(B)
                J = U.copy()
                J[:d, :d] = 0
                J[d:, d:] = 0
                T = J @ J
                close(T @ U, U @ T)
                close(W @ np.linalg.solve(B, W), B)
                assert np.linalg.eigvalsh(k * N - (W + U @ W @ U) / 2).min() > -1e-8
                h = np.trace(U @ B1).real / 2
                g = norm(H) - norm(B) / 2
                close(np.trace(T @ N), 2 * c * h)
                close(np.trace(J @ B), 2 * c * h)
                vals, M = np.linalg.eigh(Y)
                sqrtY = (M * np.sqrt(vals)) @ adj(M)
                L = (U @ D - D @ kron(eye(2), F)) @ kron(eye(2), sqrtY)
                Lo = J @ D @ kron(eye(2), sqrtY)
                Ld = L - Lo
                y = np.linalg.norm(Lo) ** 2
                close(y, np.trace(T @ W))
                close(np.linalg.norm(Ld) ** 2 + y, 4 * (g + c * h))
                close(-np.trace(X @ adj(Ld) @ Lo).real, 2 * h)
                assert -1e-8 < h <= 2 * k * c * g / (1 - mu * c * c) + 1e-8
                _, target = effects(isometry(delta, a, c), H)
                close(target[:d, :d], (1 - r) * H)
                close(target[d:, d:], r * B / 2)
                for rank in [d, 1, max(2, d - 1)]:
                    R = H if rank == d else rand_hermitian(d, rank)
                    s0 = e0 = None
                    for t in (a, c, 0):
                        sig, env = effects(isometry(delta, a, t), R)
                        if s0 is not None:
                            assert norm(sig) <= s0 + 1e-8 and norm(env) >= e0 - 1e-8
                        s0, e0 = norm(sig), norm(env)
                n += 1
    print(
        n,
        "sign and derivative checks and",
        6 * n,
        "forward and reverse step comparisons",
    )


def robust_cases():
    # The previously valid direct order alone can strictly decrease fidelity.
    X = np.array([[0, 1.0], [1, 0]])
    delta = 0.6
    a = 5 / 13
    old = None
    new = None
    for c in np.linspace(a, 0, 65):
        _, _, r = kappa_r(delta, a, c)
        W = isometry(delta, a, c)
        states = [
            effects(W, np.diag(row))[0] for row in ([1.0, 0.0], [0.0, 1.0], [0.5, 0.5])
        ]
        M = np.zeros((3, 3, 3, 3), complex)
        for i, sig in enumerate(states):
            e, V = np.linalg.eigh(sig)
            assert e[0] > -1e-12
            M[:, i, :, i] = (V * np.sqrt(e.clip(0))) @ adj(V)
        V = M.reshape(27, 3)
        close(adj(V) @ V, eye(3))
        if c == a:
            close(M[:, 2, 2, :], np.zeros((3, 3)))
        else:
            assert all(np.linalg.eigvalsh(sig).min() > 1e-10 for sig in states)
        H = rand_hermitian(3)
        out = np.einsum(
            "iajb->ij", (V @ H @ adj(V)).reshape(3, 9, 3, 9) * eye(9)[None, :, None, :]
        )
        close(out, sum(H[i, i] * sig for i, sig in enumerate(states)))
        _, G = effects(W, X)
        f = math.sqrt(1 - delta**2 * (1 - c * c))
        close(norm(G) / 2, 1 - r * (1 - f))
        newf = 1 - r * (1 - f)
        oldf = 1 - (1 - a * a) / (1 - c * c) * (1 - f)
        if old is not None:
            assert new < newf and old > oldf
        old, new = oldf, newf
    print(
        "65 minimal dilations and fidelity comparisons including negative control using the uncorrected law"
    )


def ternary():
    p = Q(5, 17)
    q = Q(7, 17)
    delta = Q(3, 5)
    a = Q(5, 13)
    assert 2 * p + q == 1 and q / p - 1 == delta * Q(2, 3)
    assert (1 - a) / (1 + a) == Q(4, 9)
    assert 1 - Q(15, 16) * a * a == Q(2329, 2704)
    # Choose c=2t/(1+t^2) at rational t, preserving exact square roots.
    last = None
    for i in range(257):
        t = Q(256 - i, 1280)
        c = 2 * t / (1 + t * t)
        s = (1 - t * t) / (1 + t * t)
        r3 = ((1 - Q(15, 16) * a * a) / (1 - Q(15, 16) * c * c)) ** 4
        assert s * s + c * c == 1 and (1 - c) / (1 + c) >= Q(4, 9)
        assert (
            Q(5, 2) * (s - Q(2, 3)) * s - 1 + Q(15, 16) * c * c
            == (75 * s * s - 80 * s - 3) / 48
            < 0
        )
        win3 = (p * delta * (s - Q(2, 3))) ** 3 * r3
        if last is not None:
            assert last < win3
        last = win3
        r = float(r3) ** (1 / 3)
        W = isometry(float(delta), float(a), float(c))
        PX = np.array([[0.5, 0.5, 0], [0.5, 0.5, 0], [0, 0, 0]])
        PY = np.array([[0.5, -0.5, 0], [-0.5, 0.5, 0], [0, 0, 0]])
        PZ = np.diag([0, 0, 1])
        states = [
            effects(W, np.diag(row))[0] for row in ([1.0, 0.0], [0.0, 1.0], [0.5, 0.5])
        ]
        weighted = [x * float(b) for b, x in zip([p, p, q], states)]
        # Dual certificate for the claimed optimal fixed measurement.
        Y = sum(b @ M for b, M in zip(weighted, [PX, PY, PZ]))
        close(Y, adj(Y))
        for b in weighted:
            assert np.linalg.eigvalsh(Y - b).min() > -1e-9
        close(np.trace(Y), float(q) + float(win3) ** (1 / 3))
    gain = ((2329 / 2704) ** (4 / 3) - 10 / 13) / 17
    print(
        "257 rational cubed excesses and primal/dual witnesses, gain",
        format(gain, ".12f"),
    )


if __name__ == "__main__":
    print("seed", seed)
    ternary()
    robust_cases()
    random_checks()
    print("Finite checks passed. The infinite families depend on the written proofs.")
