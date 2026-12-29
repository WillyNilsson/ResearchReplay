#!/usr/bin/env python3
"""Finite checks for the convex-roof and information probes in order.tex."""
import os

for var in (
    "OPENBLAS_NUM_THREADS",
    "MKL_NUM_THREADS",
    "OMP_NUM_THREADS",
    "VECLIB_MAXIMUM_THREADS",
):
    os.environ[var] = "1"
import numpy as np

if not __debug__:
    raise SystemExit("Run without -O.")
rng = np.random.default_rng(814262)
tol = 5e-10


def ad(x):
    return x.conj().T


def close(x, y):
    np.testing.assert_allclose(x, y, atol=tol, rtol=tol)


def gauss(n, r):
    return rng.normal(size=(n, r)) + 1j * rng.normal(size=(n, r))


def dm(n, r):
    v = gauss(n, r)
    t = v @ ad(v)
    return t / np.trace(t)


def positive(a):
    close(a, ad(a))
    assert np.linalg.eigvalsh(a)[0] > -tol


def bases(s, q):
    # Rows are state vectors, not bras.
    x = np.arange(s)
    a = np.arange(q)[:, None, None]
    j = np.arange(s)[None, :, None]
    u = np.exp((2j * np.pi / s) * ((a * x * x + j * x) % s)) / np.sqrt(s)
    for i in range(q):
        close(u[i] @ ad(u[i]), np.eye(s))
        for k in range(i):
            close(abs(u[i] @ ad(u[k])) ** 2, 1 / s)
    return np.einsum("ijm,ijn->ijmn", u, u.conj())


def h(z):
    return (1 - z) * np.log1p(-z) + z


def check(s, q):
    I = np.eye(s)
    mu = 1 / s
    M = 1 - mu
    P = bases(s, q)

    def prob(r):
        return np.einsum("ijmn,nm->ij", P, r).real

    def C(z):
        return h(z * M) + (s - 1) * h(-z * mu)

    l = 0.5
    Cp = M * np.log((1 + l * mu) / (1 - l * M))
    assert Cp >= 0.25
    # Use the isometric embedding of diagonal coordinates into
    # s real entries summing to zero, independent of any frame.
    for i in range(q):
        U = (prob(P[i, 0]) - mu) / np.sqrt(M)
        close(np.linalg.norm(U), 1)
        close(np.linalg.norm(U[i]), 1)
    for f in range(120):
        v = rng.dirichlet(rng.choice([0.08, 1.0, 2.0]) * np.ones(q))
        ref = P[f % q, f % s]
        t = rng.choice([0, 0.0001, 0.02, 0.125, 0.25, rng.random() / 4])
        states = [dm(s, int(rng.integers(1, s + 1))) for _ in v]
        if f % 3 == 0:
            w = 10.0 ** (-int(rng.integers(2, 12)))
            states = [(1 - w) * ref + w * r for r in states]
        rho = sum(p * r for p, r in zip(v, states))
        delta = 1 - np.trace(rho @ rho).real
        U = prob(rho) - mu
        O = np.array([prob(r)[i] - mu for i, r in enumerate(states)])
        # Both star and copied-label estimates have to hold for
        # arbitrary effect posteriors, even nearly extremal ones.
        chi = (U**2).sum(axis=1) / M
        assert chi.sum() <= 1 - delta / M + tol
        X = U / np.sqrt(M)
        Y = v[:, None] * O / np.sqrt(M)
        assert np.linalg.norm(l * X + t * Y) <= l + t * v.max() + t * t / l + tol
        a = l + t * v.max()
        for row, x2 in zip(U, chi):
            assert h(a * row).sum() <= C(a * np.sqrt(x2)) + tol
            assert C(a * np.sqrt(x2)) <= x2 * C(a) + tol
        score = h(l * U + t * v[:, None] * O).sum()
        assert score <= C(l) + t * Cp * v.max() + 20 * t * t + tol
        i = v.argmax()
        aligned = prob(P[i, 0]) - mu
        actual = h(l * aligned + t * v[:, None] * aligned).sum()
        close(actual, C(l + t * v[i]))
        assert actual >= C(l) + t * Cp * v.max() - tol
    # Direct joint effects on hidden state and measurement qudit.
    n = 3
    label = rng.dirichlet(np.ones(q))
    states = [p * dm(n, rng.integers(1, n + 1)) for p in label]
    avg = sum(states)
    tau = np.kron(avg, I) / s
    t = 0.125
    signal = np.array(
        [
            [
                (np.kron(avg, I) - np.kron(l * avg + t * states[i], P[i, j] - mu * I))
                / s
                for j in range(s)
            ]
            for i in range(q)
        ]
    )
    close(signal.mean(axis=(0, 1)), tau)
    for a in signal.reshape(-1, n * s, n * s):
        positive(a)
        close(np.trace(a), 1)
    W = np.linalg.qr(gauss(n * s, n * s))[0]
    direct = 0
    for v in W.T:
        w = np.vdot(v, tau @ v).real
        V = v.reshape(n, s)
        R = np.array([V.T @ st.T @ V.conj() / (w * s) for st in states])
        for r in R:
            positive(r)
        weights = np.trace(R, axis1=-2, axis2=-1).real
        close(weights.sum(), 1)
        Z = l * (prob(R.sum(axis=0)) - mu) + t * np.array(
            [prob(r)[i] - mu * weights[i] for i, r in enumerate(R)]
        )
        posterior = np.einsum("k,ijkl,l->ij", v.conj(), signal, v).real / w
        close(1 - Z, posterior)
        direct += w * h(Z).sum()
    assert direct <= C(l) + t * Cp + 20 * t * t + tol
    print(
        "MUB dimensions",
        s,
        q,
        "passed 120 posterior checks and",
        n * s,
        "joint effects.",
    )


def star():
    s = q = 3
    n = 2
    P = bases(s, q)
    B = []
    for group in P:
        for j in range(1, s):
            B.append(
                (group[:j].sum(axis=0) - j * group[j])
                / np.sqrt(j * (j + 1) * (1 - 1 / s))
            )
    m = len(B) + 1
    x = 0.1
    y = x / (m - 1)
    lam = y / (8 * len(B))
    D = np.diag([1 - x] + [y] * (m - 1))
    for rank in [1, 2]:
        base = dm(n, rank)
        signals = (
            [base / q for _ in range(q)]
            if rank == 1
            else [dm(n, 1) / q for _ in range(q)]
        )
        avg = sum(signals)
        state = np.kron(np.kron(avg, np.eye(s)), D).astype(complex)
        for j, b in enumerate(B):
            i = j // (s - 1)
            J = np.zeros((m, m))
            J[0, j + 1] = J[j + 1, 0] = 1.0
            state += np.kron(np.kron(lam * (avg + signals[i]), b), J)
        state /= s
        positive(state)
        close(np.trace(state.reshape(n * s, m, n * s, m), axis1=0, axis2=2), D)
        for _ in range(44):
            v = gauss(n * s, 1).ravel()
            block = np.einsum(
                "i,iajb,j->ab", v.conj(), state.reshape(n * s, m, n * s, m), v
            )
            block /= np.trace(block)
            r = np.linalg.norm(block[0, 1:])
            roots = np.linalg.eigvalsh([[1 - x, r], [r, y]])
            close(np.linalg.eigvalsh(block), np.sort([*roots] + [y] * (m - 2)))
    print("Star spectra passed 88 cases including a singular prior.")
    # The gap optimized in the manuscript is conservative.
    for G in (1, 1 / 2, 1 / 13, 1 / 113):
        t = G / 160
        close((t * G / 4 - 20 * t * t) * 1280, G * G)


if __name__ == "__main__":
    for dims in [(3, 2), (3, 3), (5, 4), (7, 7), (11, 9)]:
        check(*dims)
    star()
