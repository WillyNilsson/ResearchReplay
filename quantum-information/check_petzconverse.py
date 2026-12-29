#!/usr/bin/env python3
"""Low-dimensional numerical checks of the lifting and centered mixed estimates."""
import numpy as np

if not __debug__:
    raise SystemExit("Run with assertions enabled.")
seed = 60189279
rng = np.random.default_rng(seed)
I, kron, norm = np.eye, np.kron, np.linalg.norm


def adj(X):
    return X.conj().T


def rand(*s):
    return rng.normal(size=s) + 1j * rng.normal(size=s)


def ket(x, y):
    return np.outer(x, y.conj())


def close(x, y):
    np.testing.assert_allclose(x, y, rtol=3e-7, atol=2e-8)


def power(M, p):
    e, U = np.linalg.eigh(M)
    assert e[0] > 0
    return (U * e**p) @ adj(U)


def null(H):
    _, s, Vh = np.linalg.svd(H, full_matrices=True)
    return adj(Vh)[:, np.sum(s > 1e-10) :]


def random_pos(n):
    U = np.linalg.qr(rand(n, n))[0]
    return (U * np.exp(rng.uniform(-4, 4, n))) @ adj(U)


def J(M, N, X):
    a, U = np.linalg.eigh(M)
    b, V = np.linalg.eigh(N)
    assert min(a.min(), b.min()) > 0
    return np.sum(abs(adj(U) @ X @ V) ** 2 / (a[:, None] + b[None, :]))


def test(h, r):
    n = h * r
    phi = I(h).reshape(-1) / np.sqrt(h)
    B = null(phi[None, :])
    c = h / (h * h - 1)
    Vs = [np.sqrt(c) * kron(adj(B) @ kron(I(h), e[:, None]), I(r)) for e in I(h)]
    D = np.stack([adj(V) for V in Vs], axis=1).reshape(n * h, -1)
    Di = adj(D) / c
    close(Di @ D, I(D.shape[1]))

    def S(M):
        return adj(D) @ kron(M, I(h)) @ D

    def trA(X):
        return np.einsum("iaib->ab", X.reshape(h, r, h, r))

    def ref(H):
        return kron(I(h), H)

    def lift(v, psi):
        alpha = np.vdot(psi, v)
        z = v - alpha * psi
        beta = norm(z)
        if beta < 1e-11:
            z = rand(n)
            z -= np.vdot(psi, z) * psi
        z /= norm(z)
        R = I(n) - ket(psi, psi)
        P = null(kron(R - ket(z, z), I(h)) @ D)
        Q = null(kron(R, I(h)) @ D)
        U, s, V = np.linalg.svd(adj(P) @ S(ket(z, psi)) @ Q)
        assert s[0] > 1e-7
        DE = (D @ (P @ U[:, 0])).reshape(n, h)
        DF = (D @ (Q @ adj(V)[:, 0])).reshape(n, h)
        b0 = psi.conj() @ DF
        b0 /= norm(b0)
        if beta < 1e-11:
            l = b0
            d = np.zeros_like(l)
        else:
            l = z.conj() @ DE
            d = beta * (psi.conj() @ DE) - alpha * l
            d -= np.vdot(b0, d) * b0
        assert abs(np.vdot(l, b0)) > 1e-7
        close(np.vdot(d, b0), 0)
        raw = kron(v, l) + kron(psi, d)
        close(D @ (Di @ raw), raw)
        close(D @ (Di @ kron(psi, b0)), kron(psi, b0))
        return l, d, b0

    def entry(M, N, Z, x, y, a, b, eps):
        P = trA(ket(x, x))
        Q = trA(ket(y, y))
        q = np.sqrt(np.trace(P @ Q).real.clip(0))
        W = ref(power(P + eps * I(r), 0.5))
        v = np.linalg.solve(W, x)
        assert norm(v) ** 2 <= r + 1e-7
        u = Z @ y
        psi = np.linalg.solve(W, u)
        L = norm(psi)
        psi /= L
        l, d, b0 = lift(v, psi)
        E = np.vdot(u, M @ u).real
        e0 = kron(x, l) + kron(u / L, d)
        f0 = kron(y, b0)
        w0 = kron(u, b0)
        e, f, w = Di @ e0, Di @ f0, Di @ w0
        close(D @ e, e0)
        close(D @ f, f0)
        close(D @ w, w0)
        X = M @ Z - (I(n) - Z) @ N
        A, B, C = S(M), S(N), S(X)
        delta = np.sqrt(J(A, B, C))
        close(np.vdot(e, C @ f), np.vdot(l, b0) * np.vdot(x, X @ y))
        close(np.vdot(w, C @ f), np.vdot(u, X @ y))
        close(np.vdot(f, B @ f), b)
        close(np.vdot(w, A @ w), E)
        for t in (e, w):
            scale = np.vdot(t, A @ t).real * norm(f) ** 2 + b * norm(t) ** 2
            assert abs(np.vdot(t, C @ f)) <= delta * np.sqrt(scale) + 1e-7
        J0 = E + b * norm(u) ** 2
        close(J0, np.vdot(u, X @ y) + b * np.vdot(u, y))
        assert J0 <= b * L * np.sqrt(q * q + eps) + delta * np.sqrt(J0 / c) + 1e-7
        assert q <= norm(u) + norm((I(n) - adj(Z)) @ x) + 1e-8
        exceptional = E > 16 * (a + b) * L**2
        if exceptional:
            assert (
                norm(u)
                <= np.sqrt(2) * b * np.sqrt(q * q + eps) / (16 * (a + b))
                + np.sqrt(2 / c) * delta / (4 * np.sqrt(a + b))
                + 1e-7
            )
        return exceptional

    checks = exceptions = 0
    ls = []
    for i in range(8):
        M, N = random_pos(n), random_pos(n)
        a, U = np.linalg.eigh(M)
        b, V = np.linalg.eigh(N)
        x, y = U[:, 0], V[:, 0]
        if i % 2 == 0:
            s, F = np.linalg.eigh(trA(M))
            t, G = np.linalg.eigh(trA(N))
            Z = ref(
                F @ ((adj(F) @ G) * (t[None, :] / (s[:, None] + t[None, :]))) @ adj(G)
            )
            close(trA(M @ Z - (I(n) - Z) @ N), 0)
        else:
            Z = ref(rand(r, r))
        for eps in [0.75, 0.003, 1e-6]:
            exceptions += entry(M, N, Z, x, y, a[0], b[0], eps)
            exceptions += entry(N, M, I(n) - adj(Z), y, x, b[0], a[0], eps)
            checks += 2
        lift((0.7 + 0.3j) * x, x)
        X = M @ Z - (I(n) - Z) @ N
        ls.append(J(S(M), S(N), S(X)) / J(M, N, X))
        # Equal-marginal correction, supported in the orthogonal complement of y.
        x = V[:, 1]
        H = ket(x, y) + ket(y, x)
        ev, W = np.linalg.eigh(trA(H))
        Y = np.zeros((n, n), complex)
        for j in range(r):
            z = W[:, j]
            a0 = null((y.reshape(h, r) @ z.conj()).conj()[None, :])[:, 0]
            w = kron(a0, z)
            Y += ev[j] * ket(w, w)
        close(trA(H - Y), 0)
        close(Y @ y, 0)
        close(norm(Y), norm(trA(H)))
    print(
        "h,r",
        h,
        r,
        "row and column tests",
        checks,
        "exceptional branches",
        int(exceptions),
        "parallel lifts and marginal corrections",
        8,
        "minimum sampled ratio",
        round(min(ls), 8),
    )
    if h == 2 * r:
        # Without the prescribed numerator, the mixed estimate fails.
        x = I(h)[:, :r].reshape(-1) / np.sqrt(r)
        y = I(h)[:, r:].reshape(-1) / np.sqrt(r)
        X = ket(x, y)
        ps = []
        for t in [1e-2, 1e-4, 1e-6]:
            M = I(n) - (1 - t) * ket(x, x)
            N = I(n) - (1 - t) * ket(y, y)
            close(2 * t * J(M, N, X), 1)
            ps.append(J(S(M), S(N), S(X)))
        assert ps[-1] < 2 * ps[0]
        print(
            "  arbitrary numerator, output bounded at",
            np.round(ps, 6),
            "when input reaches",
            int(0.5 / t),
        )


if __name__ == "__main__":
    print("seed", seed)
    for h, r in ((2, 1), (4, 2), (5, 2)):
        test(h, r)
    print("Finite diagnostics passed. Uniform estimates require the written proof.")
