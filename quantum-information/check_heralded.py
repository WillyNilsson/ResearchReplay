"""Deterministic small checks for the heralded-simulation formulas. Requires NumPy."""

if not __debug__:
    raise SystemExit("Run with assertions enabled.")
import os

for key in (
    "VECLIB_MAXIMUM_THREADS",
    "OMP_NUM_THREADS",
    "MKL_NUM_THREADS",
    "OPENBLAS_NUM_THREADS",
    "BLIS_NUM_THREADS",
):
    os.environ[key] = "1"

import numpy as np
from itertools import product
from math import sqrt


rng = np.random.default_rng(20261230)


def gaussian(rows, cols):
    return rng.normal(size=(rows, cols)) + 1j * rng.normal(size=(rows, cols))


def unitary(n):
    q, r = np.linalg.qr(gaussian(n, n))
    return q * (np.diag(r) / np.abs(np.diag(r)))


def close(x, y):
    np.testing.assert_allclose(x, y, atol=1e-10, rtol=1e-10)


def psd(x):
    close(x, x.conj().T)
    assert np.linalg.eigvalsh(x).min() >= -1e-10


def outer(z):
    return np.outer(z, z.conj())


def bell(d):
    vecs = []
    for t, w in product(range(d), repeat=2):
        v = np.zeros((d, d), dtype=complex)
        for a in range(d):
            v[a, (a + t) % d] = np.exp(2j * np.pi * w * a / d) / sqrt(d)
        vecs.append(v.flatten())
    a = np.array(vecs).conj()
    close(a @ a.conj().T, np.eye(d * d))
    return a


def last_trace(z, d):
    k = len(z) // d
    return np.trace(z.reshape(k, d, k, d), axis1=1, axis2=3)


def map_x(ops, z, d):
    return sum(np.kron(v, np.eye(d)) @ z @ np.kron(v.conj().T, np.eye(d)) for v in ops)


def test_choi():
    k, m, b = 3, 5, 2
    for _ in range(10):
        ops = unitary(m * 2)[:, :k].reshape(2, m, k)
        w = gaussian(b, m)
        x = gaussian(k * b, k * b)
        x += x.conj().T
        x1 = map_x(ops, x, b)
        d = outer(w.conj().T.flatten())
        choi = sum(outer((w @ a).T.flatten()) for a in ops)
        close(np.trace(x.T @ choi), np.trace(d @ x1))
        close(last_trace(d, b), w.conj().T @ w)
    print("Choi pairing and transposition passed 10 rectangular complex tests.")


def test_weight(k, p, is_identity):
    scale = 1 - 1 / (k * k)
    u = unitary(k)
    ent = outer(u.flatten() / sqrt(k))
    x = ent - np.eye(k * k) / (k * k)
    if is_identity:
        ops = [np.eye(k)]
        r = scale * np.eye(k)
        opt = k * ent
        raw = k * scale
    else:
        ops = [sqrt(p) * np.eye(k + 1, k)]
        for a in range(k):
            w = np.zeros((k + 1, k))
            w[k, a] = sqrt(1 - p)
            ops.append(w)
        r = np.diag([p * scale] * k + [0.0])
        opt = np.pad(k * ent, ((0, k), (0, k)))
        raw = p * k * scale
    a = len(r)
    x1 = map_x(ops, x, k)
    psd(np.kron(r, np.eye(k)) - x1)
    psd(opt)
    close(np.trace(r), raw)
    close(np.trace(opt @ x1), raw)
    d = k + 1
    xpad = np.zeros((a, d, a, d), dtype=complex)
    xpad[:, :k, :, :k] = x1.reshape(a, k, a, k)
    dpad = np.zeros_like(xpad)
    dpad[:, :k, :, :k] = opt.reshape(a, k, a, k)
    dpad[:, k, :, k] = np.eye(a) - last_trace(opt, k)
    xpad, dpad = [v.reshape(a * d, a * d) for v in (xpad, dpad)]
    close(last_trace(dpad, d), np.eye(a))
    transform = np.kron(np.eye(a), bell(d))

    def dress(z):
        return transform @ np.kron(z, np.eye(d)) @ transform.conj().T

    aa = dress(xpad)
    qq = d * dress(dpad)
    alpha = 1.8
    image_id = sum(v @ v.conj().T for v in ops)
    y = np.kron(alpha * image_id, np.eye(d * d)) - aa
    w = np.eye(len(y)) - qq
    residual = np.kron(r, np.eye(d * d)) - aa
    psd(y)
    psd(residual)
    psd(y - residual)
    psd(qq)
    close(np.trace(w @ y) / np.trace(y), raw / (k * alpha))
    close(np.trace(residual) / np.trace(y), raw / (k * alpha))
    for j in range(d * d):
        close(w[j :: d * d, j :: d * d], np.zeros((a, a)))
    # Check the conjugation and one sparse-support bound after spreading.
    l = 5
    basis = [unitary(l) for _ in range(d * d)]
    s = np.zeros((d * d * l, d * d * l), dtype=complex)
    for i, base in enumerate(basis):
        s[i * l : (i + 1) * l, i * l : (i + 1) * l] = base.conj().T
    v = np.kron(np.eye(a), s)
    ws = v @ np.kron(w, np.eye(l)) @ v.conj().T
    ys = v @ np.kron(y, np.eye(l) / l) @ v.conj().T
    close(np.trace(ws @ ys), np.trace(w @ y))
    for i, j in product(range(d * d), repeat=2):
        ia = np.arange(a)[:, None] * d * d * l + i * l + np.arange(l)
        ja = np.arange(a)[:, None] * d * d * l + j * l + np.arange(l)
        got = ws[np.ix_(ia.flatten(), ja.flatten())]
        expected = np.kron(w[i :: d * d, j :: d * d], basis[i].conj().T @ basis[j])
        close(got, expected)
    return float((np.trace(w @ y) / np.trace(y)).real)


def test_schmidt_truncation():
    # Projecting a rank-r matrix on matching labels, retaining the r largest.
    for _ in range(100):
        m, a, b = 7, 3, 4
        rank = rng.integers(1, m + 1)
        z = gaussian(m * a, rank) @ gaussian(rank, m * b)
        z /= np.linalg.norm(z)
        blocks = z.reshape(m, a, m, b)
        probs = np.array([np.linalg.norm(blocks[j, :, j, :]) ** 2 for j in range(m)])
        loss = 1 - sum(probs)
        assert np.sort(probs)[: m - rank].sum() <= loss + 1e-10
    print("Matching-label truncation passed 100 tests.")


def test_invariant():
    for r in (1, 2, 3):
        d = 2 * (r + 1)
        v = np.zeros((d, d))
        for i in range(0, d, 2):
            v[i, i + 1], v[i + 1, i] = 1.0, -1.0
        v = v.flatten() / sqrt(d)
        swap = (
            np.eye(d * d)
            .reshape(d, d, d, d)
            .transpose(1, 0, 2, 3)
            .reshape(d * d, d * d)
        )
        pa = (np.eye(d * d) - swap) / 2
        z = (np.eye(d * d) + swap) / 2 + outer(v)

        def gamma(a, b):
            return a.reshape(d, b, d, b).transpose(0, 3, 2, 1).reshape(d * b, d * b)

        gz = gamma(z, d)
        psd(gz)
        close(pa @ z @ pa, outer(v))
        flag = outer(np.array([1.0, 1j]) / sqrt(2))
        inv = np.kron(z, flag) + np.kron(gz, flag.conj())
        close(gamma(inv, 2 * d), inv)
        psd(inv)
    print(
        "Symmetric support, antisymmetric projection and conjugate flags passed for r=1,2,3."
    )


if __name__ == "__main__":
    test_choi()
    for k in (2, 3):
        ref = test_weight(k, 1.0, True)
        for p in (0.0, 0.3, 0.7, 1.0):
            close(test_weight(k, p, False), p * ref)
    print(
        "Bell primal, dual, spread and erasure factors passed at k=2,3 and p=0,.3,.7,1."
    )
    test_schmidt_truncation()
    test_invariant()
