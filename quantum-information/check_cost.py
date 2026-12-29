"""Small independent checks on the cost-profile constructions. Requires NumPy."""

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

import itertools
from math import sqrt
import numpy as np


rng = np.random.default_rng(20261229)


def close(x, y):
    np.testing.assert_allclose(x, y, atol=3e-11, rtol=3e-11)


def random_matrix(rows, cols):
    return rng.normal(size=(rows, cols)) + 1j * rng.normal(size=(rows, cols))


def unitary(n):
    q, r = np.linalg.qr(random_matrix(n, n))
    return q * (np.diag(r) / abs(np.diag(r)))


def normalized(z):
    return z / np.linalg.norm(z)


def positive(z):
    close(z, z.conj().T)
    assert np.linalg.eigvalsh(z).min() >= -1e-10


def pt(z, q):
    """Transpose a final factor of size q."""
    r = len(z) // q
    return z.reshape(r, q, r, q).transpose(0, 3, 2, 1).reshape(z.shape)


def nilpotents(count):
    a = np.array([[0, 1], [0, 0]], dtype=np.int64)
    if count == 1:
        return [a]
    if count == 2:
        return [a, a.T]
    old = nilpotents(count - 2)
    unit = np.eye(len(old[0]), dtype=np.int64)
    return [np.kron(a, unit), np.kron(a.T, unit)] + [
        (np.kron(a + a.T, unit) + np.kron(np.eye(2, dtype=int), v + unit)) % 2
        for v in old
    ]


def matrix_family(q):
    n = 1 << (q // 2)
    eye = np.eye(n, dtype=np.int64)
    words = nilpotents(q - 1)
    for m in words:
        assert not np.any((m @ m) % 2)
    for m, v in itertools.combinations(words, 2):
        assert np.array_equal((v @ m + m @ v) % 2, eye)
    ww = [np.eye(2 * n, dtype=np.int64)] + [
        np.block([[w, eye], [eye, w]]) for w in words
    ]
    for i, wi in enumerate(ww):
        assert np.array_equal((wi @ wi) % 2, ww[0])
        if i:
            for j, wj in enumerate(ww):
                if i != j and j:
                    sm = (words[i - 1] + words[j - 1]) % 2
                    assert np.array_equal(
                        (wi @ wj) % 2, (np.kron(np.eye(2, dtype=int), sm) @ wi) % 2
                    )
    return ww


def permutations(q):
    ww = matrix_family(q)
    s = 1 << (len(ww[0]) // 2)
    powers = 2 ** np.arange(len(ww[0]) - 1, -1, -1)
    bits = (np.arange(s * s)[:, None] // powers[None, :]).T % 2
    unitaries = []
    for w in ww:
        indices = powers @ ((w @ bits) % 2)
        assert np.array_equal(np.sort(indices), np.arange(s * s))
        v = np.eye(s * s)[indices].T
        unitaries.append(v)
    return unitaries, s


def check_shields():
    for q in range(2, 12):
        matrix_family(q)
    for q in (2, 3, 4, 5):
        v, s = permutations(q)
        for a, b in itertools.permutations(v, 2):
            z = pt(a @ b.T, s) / sqrt(s)
            for proj in (z @ z.T, z.T @ z):
                close(proj @ proj, proj)
                close(np.trace(proj), s)
                close(pt(proj, s), proj)
            close(z @ z.T @ z, z)
            close(np.sum(z * z), s)
    print(
        "Auxiliary permutations passed for q=2 through 5. Binary matrix identities passed through q=11."
    )


def check_bases():
    q, d, k = 4, 9, 3
    bases = [unitary(d) for _ in range(q)]
    probs = np.array([0.47, 0.31, 0.19, 0.03])
    eta = []
    for i in range(q):
        v = normalized(random_matrix(k, k + 2))
        eta.append(v @ v.conj().T)
    # Independent trace calculation in FE x D coordinates.
    states = []
    for x in range(d):
        tau = sum(
            p * np.kron(h, np.outer(u[:, x], u[:, x].conj()))
            for p, h, u in zip(probs, eta, bases)
        )
        states.append(tau / d)
    basis = unitary(d * k)
    true = np.array([np.diag(basis.conj().T @ z @ basis) for z in states]).real
    maps = [z.conj().reshape(k, d).T / sqrt(d) for z in basis.T]
    close(sum(l.conj().T @ l for l in maps), np.eye(k))
    got = np.array(
        [
            sum(
                p * np.diag(u.T @ l @ h @ l.conj().T @ u.conj())
                for p, h, u in zip(probs, eta, bases)
            )
            for l in maps
        ]
    ).T
    close(got, true)
    close(true.sum(), 1)
    idx = np.argsort(-true, axis=0)
    rank_entropy = 0.0
    sorted_probs = np.take_along_axis(true, idx, axis=0)
    for j in range(1, d + 1):
        tops = idx[:j, :]
        peak = sorted_probs[:j].sum()
        effects = [np.zeros((k, k), dtype=complex) for _ in range(q)]
        coherence = 0.0
        for y, l in enumerate(maps):
            mats = [u[:, tops[:, y]].conj() for u in bases]
            for i, w in enumerate(mats):
                effects[i] += l.conj().T @ w @ w.conj().T @ l
            for a, b in itertools.combinations(mats, 2):
                coherence = max(coherence, np.linalg.norm(a.conj().T @ b, 2))
        close(sum(p * np.trace(z @ t) for p, z, t in zip(probs, eta, effects)), peak)
        positive((1 + (q - 1) * coherence) * np.eye(k) - sum(effects))
        if j < d:
            rank_entropy += (1 - peak) * np.log1p(1 / j)
    close(rank_entropy, np.log(np.arange(1, d + 1)) @ sorted_probs.sum(axis=1))
    shannon = -(true * np.log(true / true.sum(axis=0))).sum()
    assert rank_entropy <= shannon + 1e-10
    print(
        "Complex POVM transpose, list probabilities, Gram inequality and entropy summation passed."
    )


def check_profile_correction():
    # Deliberately small shield. The asymptotic error need not be small.
    q, d, r = 2, 2, 2
    v, s = permutations(q)
    p = [0.27, 0.73]
    rr = [normalized(random_matrix(r, 3)) for _ in p]
    u = [unitary(d) for _ in p]
    # Coordinates are I,C,Iprime,B,R,Ashield,Bshield. Label sectors remain explicit.
    shape = (q, d, q, d, r, s, s)
    size = int(np.prod(shape))
    cross = np.zeros((size, size), dtype=complex)
    fill = np.zeros_like(cross)
    diag = np.zeros_like(cross)

    def sector(i, x, j, y):
        start = (((i * d + x) * q + j) * d + y) * (r * s * s)
        return slice(start, start + r * s * s)

    def t_bob(z):
        axes = list(range(2 * len(shape)))
        for b in (2, 3, 6):
            axes[b], axes[b + 7] = axes[b + 7], axes[b]
        return z.reshape(shape + shape).transpose(axes).reshape(z.shape)

    for i, x in itertools.product(range(q), range(d)):
        a = sector(i, x, i, x)
        diag[a, a] = p[i] * np.kron(rr[i] @ rr[i].conj().T, np.eye(s * s))
    bound = 0.0
    for i, j in itertools.combinations(range(q), 2):
        vpair = v[i] @ v[j].T
        z = pt(vpair, s) / sqrt(s)
        for x, y in itertools.product(range(d), repeat=2):
            h = np.vdot(u[j][:, y], u[i][:, x])
            a, b = sector(i, x, i, x), sector(j, y, j, y)
            cross[a, b] = sqrt(p[i] * p[j]) * h * np.kron(rr[i] @ rr[j].conj().T, vpair)
            cross[b, a] = cross[a, b].conj().T
            c, e = sector(i, x, j, y), sector(j, y, i, x)
            fill[c, c] += (
                abs(h) * sqrt(s) * p[i] * np.kron(rr[i] @ rr[i].conj().T, z @ z.T)
            )
            fill[e, e] += (
                abs(h) * sqrt(s) * p[j] * np.kron(rr[j] @ rr[j].conj().T, z.T @ z)
            )
            bound += (p[i] + p[j]) * abs(h) / (d * sqrt(s))
    close(np.trace(diag), d * s * s)
    close(np.trace(fill) / (d * s * s), bound)
    assert bound <= (q - 1) * sqrt(d / s) + 1e-10
    positive(diag + cross)
    positive(fill + t_bob(cross))
    ans = diag + cross + fill + t_bob(cross)
    mask = np.array(
        [
            i == j
            for i, x, j, y, r0, a, b in itertools.product(*(range(u) for u in shape))
        ]
    )
    close((diag + cross)[~mask], 0.0)
    close((fill + t_bob(cross))[mask], 0.0)
    close(t_bob(ans), ans)
    close(t_bob(fill), fill)
    print(
        "Weighted profile lift passed positivity of both summands, separation of index sectors, transpose invariance and trace bounds."
    )


def check_finite_correction():
    # Test the first lift with nonuniform weights and singular blocks.
    r, a, s = 3, 2, 4
    p = np.array([0.14, 0.33, 0.53])
    w = [normalized(random_matrix(a, 1)) for _ in p]
    f = np.array([[1.0, 0, 0, 0], [0, 0, 1, 0], [0, 1, 0, 0], [0, 0, 0, -1.0]])
    words = [(0, 0), (1, 0), (1, 1)]

    def reorder(m):
        return (
            m.reshape((2,) * 8)
            .transpose(0, 2, 1, 3, 4, 6, 5, 7)
            .reshape((s * s, s * s))
        )

    v = [reorder(np.kron(*[f if bit else np.eye(4) for bit in bits])) for bits in words]
    shape = (r, r, a, s, s)
    size = int(np.prod(shape))
    base = np.zeros((size, size), dtype=complex)
    flip = np.zeros_like(base)
    correction = np.zeros_like(base)

    def sector(i, j):
        start = (i * r + j) * a * s * s
        return slice(start, start + a * s * s)

    def t_bob(z):
        return (
            z.reshape(shape + shape)
            .transpose(0, 6, 2, 3, 9, 5, 1, 7, 8, 4)
            .reshape(z.shape)
        )

    for i in range(r):
        ix = sector(i, i)
        base[ix, ix] = p[i] * np.kron(w[i] @ w[i].conj().T, np.eye(s * s))
    exact = 0.0
    for i, j in itertools.combinations(range(r), 2):
        d = sum(x != y for x, y in zip(words[i], words[j]))
        cross = v[i] @ v[j].T
        ix, iy = sector(i, i), sector(j, j)
        flip[ix, iy] = sqrt(p[i] * p[j]) * np.kron(w[i] @ w[j].conj().T, cross)
        flip[iy, ix] = flip[ix, iy].conj().T
        proj = (pt(cross, s) @ pt(cross, s).T) / (2**d)
        for n, m in [(i, j), (j, i)]:
            k = sector(n, m)
            correction[k, k] += (
                p[n] * 2 ** (d / 2) * np.kron(w[n] @ w[n].conj().T, proj)
            )
        exact += (p[i] + p[j]) * 2 ** (-d / 2)
    positive(base + flip)
    positive(correction + t_bob(flip))
    close(np.trace(correction) / s**2, exact)
    res = base + flip + correction + t_bob(flip)
    close(res, t_bob(res))
    print("Finite lift passed for singular blocks and unequal label weights.")


def check_kernel():
    # A nonnormal cross term killed by complete dephasing.
    mat = np.array([[0, 0.6j, 0.7 - 0.2j], [0.8, 0, 0.4 + 0.5j], [0.1j, -0.7, 0]])
    u, s, vh = np.linalg.svd(mat)
    s /= s.sum()
    states = [u * np.sqrt(s), vh.conj().T * np.sqrt(s)]
    cross = states[0] @ states[1].conj().T
    close(np.diag(cross), 0)
    close(states[0].conj().T @ states[0], states[1].conj().T @ states[1])
    v = np.zeros((3, 3, 3), dtype=complex)
    for i in range(3):
        v[i, i, i] = 1
    w = unitary(12)[:, :3].reshape(4, 3, 3)
    for j in (v, w, np.eye(3).reshape(3, 1, 3)):
        outputs = [
            np.einsum("abk,ke->abe", j, vec).reshape(j.shape[0], -1) for vec in states
        ]
        env = [o.T @ o.conj() for o in outputs]
        root = []
        for rho in env:
            vals, vecs = np.linalg.eigh(rho)
            vals[vals < 1e-12] = 0
            root.append((vecs * np.sqrt(vals)) @ vecs.conj().T)
        fid = np.linalg.svd(root[0] @ root[1], compute_uv=False).sum()
        original = outputs[0] @ outputs[1].conj().T
        close(fid, np.linalg.svd(original, compute_uv=False).sum())
        if j is v:
            close(fid, 0)
        t = abs(np.linalg.eigvalsh(env[0] - env[1])).sum() / 2
        assert t * t + fid * fid <= 1 + 1e-10
    print("Non-Hermitian SVD cross term, fidelity and trace-distance bounds passed.")


if __name__ == "__main__":
    check_shields()
    check_bases()
    check_finite_correction()
    check_profile_correction()
    check_kernel()
