"""Deterministic NumPy checks for the two-signal invariant cost construction."""

if not __debug__:
    raise SystemExit("Run with assertions enabled.")
import os

for key in (
    "VECLIB_MAXIMUM_THREADS",
    "OMP_NUM_THREADS",
    "MKL_NUM_THREADS",
    "OPENBLAS_NUM_THREADS",
):
    os.environ[key] = "1"

import numpy as np

rng = np.random.default_rng(20261229)


def gaussian(*shape):
    return rng.standard_normal(shape) + 1j * rng.standard_normal(shape)


def fourier(d):
    return np.exp(2j * np.pi * np.outer(np.arange(d), np.arange(d)) / d) / np.sqrt(d)


def close(x, y):
    np.testing.assert_allclose(x, y, atol=3e-11, rtol=3e-11)


def matrix_check(d):
    # Axes are C_A, X_A, C_B, X_B, Alice's residual, J_A, J_B.
    r, e = 2, 3
    dims = (2, d, 2, d, r, d, d)
    n = int(np.prod(dims))
    W = fourier(d)
    psi = np.zeros(dims[:-2] + (e, d), complex)
    for i, (p, U) in enumerate(zip((0.31, 0.69), (np.eye(d), W.conj().T))):
        phi = gaussian(r, e)
        phi /= np.linalg.norm(phi)
        for x in range(d):
            psi[i, x, i, x] = np.sqrt(p / d) * phi[:, :, None] * U[:, x]
    psi = psi.reshape(-1, e * d)
    raw = np.kron(psi @ psi.conj().T, np.eye(d * d) / (d * d))
    indices = np.arange(n).reshape(dims)
    take = indices.copy()
    take[0] = indices[0].swapaxes(-2, -1)
    phases = np.ones(dims, complex)
    phases[0] = np.sqrt(d) * W
    tau = raw[np.ix_(take.ravel(), take.ravel())]
    tau *= np.outer(phases.ravel(), phases.ravel().conj())
    exchange = np.flip(indices.transpose(0, 5, 2, 6, 4, 1, 3), axis=2).ravel()
    chi = tau[np.ix_(exchange, exchange)]
    nu = (tau + chi) / 2
    perm = list(range(14))
    for j in (2, 3, 6):
        perm[j], perm[j + 7] = perm[j + 7], perm[j]
    pt = nu.reshape(dims + dims).transpose(perm).reshape(n, n)
    close(nu, pt)
    close(nu, nu.conj().T)
    close(np.trace(nu), 1)
    assert np.linalg.eigvalsh(nu)[0] >= -2e-11
    # Bell amplitudes after both local controlled shifts, for each outcome.
    i, j = np.indices(dims)[[0, 2]].reshape(2, n)
    for a, b in np.ndindex(2, 2):
        amp = ((i ^ a) == (j ^ b)) / np.sqrt(2)
        close(nu * np.outer(amp, amp), (tau if a == b else chi) / 4)


def entropy(v):
    """Trace times Shannon entropy, allowing zero mass."""
    p = v[v > 0]
    return -p @ np.log(p / p.sum()) if p.size else 0.0


def entropy_check(d, priors, eta):
    W = fourier(d)
    U = (np.eye(d), W.conj().T)
    k = len(eta[0])
    weighted = [p * t for p, t in zip(priors, eta)]
    vals, vecs = np.linalg.eigh(weighted[0] - weighted[1])
    g = (1 + np.abs(vals).sum()) / 2
    # An overcomplete rank-one POVM, and the Helstrom-then-basis POVM.
    random_rows, _ = np.linalg.qr(gaussian(k * d + 7, k * d))
    chosen = np.vstack(
        [np.kron(v.conj(), U[int(lam < 0)].conj().T) for lam, v in zip(vals, vecs.T)]
    )
    for rows in (random_rows, chosen):
        L = rows.reshape(-1, k, d).transpose(0, 2, 1) / np.sqrt(d)
        close(np.einsum("yak,yal->kl", L.conj(), L), np.eye(k))
        # Direct Born probabilities, computed independently of the instrument.
        law = np.empty((len(rows), 2, d))
        for i, x in np.ndindex(2, d):
            v = U[i][:, x]
            state = np.kron(weighted[i], np.outer(v, v.conj())) / d
            law[:, i, x] = np.einsum("yl,yl->y", rows @ state, rows.conj()).real
        close(law.sum(), 1)
        error = conditional = 0.0
        for obs, op in zip(law, L):
            A, B = (op @ t @ op.conj().T for t in weighted)
            standard = A.diagonal().real
            first, second = ((W.conj().T @ t @ W).diagonal().real for t in (A, B))
            close(obs, np.stack((standard, second)))
            r = np.minimum(first, second).sum()
            assert (
                entropy(standard) + entropy(first) >= standard.sum() * np.log(d) - 2e-11
            )
            assert entropy(obs) >= r * np.log(d) - 2e-11
            error += r
            conditional += entropy(obs)
        assert error >= 1 - g - 2e-11
        assert conditional >= (1 - g) * np.log(d) - 2e-11
        if rows is chosen:
            assert conditional <= (1 - g) * np.log(d) + np.log(2) + 2e-11


if __name__ == "__main__":
    for d in (2, 3):
        matrix_check(d)
    print(
        "Invariant density matrices and all four parity outcomes passed for d = 2, 3."
    )
    for d in (2, 3, 5, 11):
        for rank, p in ((1, 0.5), (2, 0.31), (4, 0.78)):
            states = []
            for _ in range(2):
                v = gaussian(3, rank)
                states.append(v @ v.conj().T / np.linalg.norm(v) ** 2)
            entropy_check(d, (p, 1 - p), states)
        entropy_check(d, (0.5, 0.5), [states[0]] * 2)
        entropy_check(d, (0.41, 0.59), [np.diag([1, 0]), np.diag([0, 1])])
        entropy_check(d, (0, 1), states)
    print(
        "Complex POVMs, instrument laws and both entropy bounds passed for d = 2, 3, 5, 11."
    )
