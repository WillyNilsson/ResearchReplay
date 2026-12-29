#!/usr/bin/env python3
"""Finite checks for the dual quadratic form and the Petz endpoint."""
if not __debug__:
    raise SystemExit("Run without -O.")
import numpy as np

rng = np.random.default_rng(746471)


def rand(*s):
    return rng.normal(size=s) + 1j * rng.normal(size=s)


def ad(X):
    return X.conj().T


def close(x, y):
    np.testing.assert_allclose(x, y, atol=2e-8, rtol=3e-8)


def J(A, B, X, u):
    a, U = np.linalg.eigh(A)
    b, W = np.linalg.eigh(B)
    z = abs(ad(U) @ X @ W) ** 2
    d = (1 - u) * a[:, None] + u * b[None, :]
    ok = d > 1e-10
    assert np.sum(z[~ok]) < 1e-12
    return np.sum(z[ok] / d[ok])


N = 0
miss = 0
for d, r, s, k, l, m, n in [
    (2, 2, 1, 1, 2, 2, 4),
    (3, 2, 3, 2, 1, 3, 3),
    (3, 1, 2, 3, 2, 2, 5),
    (2, 2, 3, 4, 3, 4, 1),
]:
    for trial in range(24):
        H = rand(d * r, k)
        L = rand(d * s, l)
        W = rand(k, l)
        V = np.linalg.qr(rand(m * n, d))[0].reshape(m, n, d)

        def lift(M, w, q):
            return np.einsum("jei,iaq->jaeq", V, M.reshape(d, w, q)).reshape(
                m * w, n * q
            )

        H1, L1 = lift(H, r, k), lift(L, s, l)
        K = np.kron(np.eye(n), W)
        X = H @ W @ ad(L)
        XX = H1 @ K @ ad(L1)
        A = H1 @ ad(H1)
        B = L1 @ ad(L1)
        a = ad(H1) @ H1
        b = ad(L1) @ L1
        LL = L.reshape(d, s, l)
        E = np.einsum("jer,jfs,rpk,spl->ekfl", V, V.conj(), LL, LL.conj()).reshape(
            n * l, n * l
        )
        Y = np.einsum(
            "jer,jfs,rpk,spl,wk->ewfl", V, V.conj(), LL, LL.conj(), W.conj()
        ).reshape(n * k, n * l)
        close(E, b.conj())
        close(Y, (K @ b).conj())
        Z = np.einsum("jei,peq,iaqb->japb", V, V.conj(), X.reshape(d, r, d, s)).reshape(
            m * r, m * s
        )
        close(XX, Z)
        close(np.trace(K @ b @ ad(K)), np.trace(W @ ad(L) @ L @ ad(W)))
        for u in [0, 0.03, 0.37, 0.5, 0.75, 0.98, 1]:
            j = J(A, B, XX, u)
            jj = J(H @ ad(H), L @ ad(L), X, u)
            assert j <= jj + 1e-8
            if 0 < u < 1:
                close(j, (np.trace(K @ b @ ad(K)) - u * J(a.conj(), E, Y, u)) / (1 - u))
                N += 1
        if np.linalg.norm((np.eye(n * k) - a @ np.linalg.pinv(a)) @ K @ b) > 1e-6:
            miss += 1
print("Duality", N, "cases, incl.", miss, "triples with nonzero rows off support")


def sqrtp(A, p=0.5):
    e, U = np.linalg.eigh(A)
    return (U * (np.where(e > 1e-12, e, 1.0) ** p * (e > 1e-12))) @ ad(U)


kron = np.kron


def ptr(X, h, r):
    return np.einsum("iaib->ab", X.reshape(h, r, h, r))


def ptr2(X, h, r):
    return np.einsum("iaja->ij", X.reshape(h, r, h, r))


count = 0
worst = 0
for h in (2, 3):
    b = h + 1
    for z in range(25):
        U = np.eye(h * b)
        w = rand(h, b)
        w[:, 0] = 0
        w = w.reshape(-1, 1) / np.linalg.norm(w)
        Pi = U - w @ ad(w)
        W = Pi @ rand(h * b, h * b)
        G = W @ ad(W) + Pi
        T = kron(sqrtp(ptr2(G, h, b), -0.5), np.eye(b))
        G = T @ G @ T
        C = G[::b, ::b]
        ev, V = np.linalg.eigh(C)
        I = np.eye(h)
        for r in (h, h + 1):
            phi = sum(kron(V[:, i], np.eye(r)[i]) for i in range(h)) / np.sqrt(h)
            P = np.outer(phi, phi.conj())
            y = kron(V[:, 0], np.eye(r)[1 if r == h else h])
            Z = np.outer(y, phi.conj())
            Z += ad(Z).copy()
            Q = np.eye(h * r) - P
            if r == h:
                H = ptr(Z, h, r)
                Z -= Q @ kron(I, H) @ Q / (h - 2 / h)
            else:
                yy = kron(V[:, 1], np.eye(r)[h])
                zz = kron(V[:, 1], np.eye(r)[0])
                R = np.outer(yy, zz.conj()) / np.sqrt(h)
                Z -= R + ad(R)
            close(ptr(Z, h, r), 0)
            close(Z @ P, np.outer(y, phi.conj()))
            L = np.einsum(
                "iajb,rs->irajsb", sqrtp(G).reshape(h, b, h, b), np.eye(r)
            ).reshape(h * b * r, h * b * r)
            t0 = 1e-11
            A = kron(Q + np.sqrt(t0) * P, np.eye(b)) @ ad(L)
            U1, E1, _ = np.linalg.svd(A, full_matrices=False)
            U1 = U1[:, E1 > 1e-10]
            P1 = kron(P, np.eye(b))
            target = kron(P, np.diag([1] + [0] * h))
            close(P1 @ U1 @ ad(U1) @ P1, target)
            D = Z @ (np.sqrt(t0) * Q + P)
            g = (
                np.linalg.norm(L @ kron(D, np.eye(b)) @ U1) ** 2
                / np.linalg.norm(D) ** 2
            )
            worst = max(worst, abs(g - ev[0]))
            count += 1
assert worst < 1e-5, worst
print(count, "Petz endpoint tests, both reference sizes passed")

import numpy as np

rng = np.random.default_rng(746471)


def rand(*s):
    return rng.normal(size=s) + 1j * rng.normal(size=s)


def ad(X):
    return X.conj().T


def close(x, y):
    np.testing.assert_allclose(x, y, atol=2e-8, rtol=3e-8)


def sqrtp(A, p=0.5):
    e, U = np.linalg.eigh(A)
    return (U * (np.where(e > 1e-12, e, 1.0) ** p * (e > 1e-12))) @ ad(U)


kron = np.kron


def ptr(X, h, r):
    return np.einsum("iaib->ab", X.reshape(h, r, h, r))


def ptr2(X, h, r):
    return np.einsum("iaja->ij", X.reshape(h, r, h, r))


def lift(G, h, b, r):
    return np.einsum(
        "iajb,rs->irajsb", sqrtp(G).reshape(h, b, h, b), np.eye(r)
    ).reshape(h * b * r, h * b * r)


count = 0
worst = 0
lowchecks = 0
for h in (2, 3, 4):
    b = h
    for z in range(8):
        U = np.eye(h * b)
        w = rand(h, b) if z else np.eye(h)
        w = w.reshape(-1, 1) / np.linalg.norm(w)
        Pi = U - w @ ad(w)
        W = Pi @ rand(h * b, h * b)
        G = W @ ad(W) + Pi if z else Pi
        T = kron(sqrtp(ptr2(G, h, b), -0.5), np.eye(b))
        G = T @ G @ T
        w = np.linalg.solve(T, w).reshape(h, b)
        for r in range(1, h + 1):
            V = np.linalg.qr(rand(h, r))[0]
            P_L = np.eye(b) - np.linalg.pinv((ad(V) @ w).conj()) @ (ad(V) @ w).conj()
            C = ptr2(kron(np.eye(h), P_L) @ G, h, b)
            ev, B = np.linalg.eigh(C)
            if not z:
                close(ev[0], 0 if r == h else 1 - h * r / (h * h - 1))
            phi = V.reshape(-1) / np.sqrt(r)
            P = np.outer(phi, phi.conj())
            y = kron(B[:, 0], np.eye(r)[0])
            y *= np.exp(-1j * np.angle(np.vdot(phi, y)))
            Z = np.outer(y, phi.conj())
            Z = Z + ad(Z) - np.vdot(phi, y).real * P
            Q = np.eye(h * r) - P
            D = ptr(Z, h, r)
            D0 = np.trace(D) * np.eye(r) / r
            H = D0 / (h - 1 / r)
            if r > 1:
                H += (D - D0) / (h - 2 / r)
            Z -= Q @ kron(np.eye(h), H) @ Q
            close(ptr(Z, h, r), 0)
            close(Z @ P, np.outer(y, phi.conj()))
            L = lift(G, h, b, r)
            t0 = 1e-11
            A = kron(Q + np.sqrt(t0) * P, np.eye(b)) @ ad(L)
            U1, E1, _ = np.linalg.svd(A, full_matrices=False)
            U1 = U1[:, E1 > 1e-10]
            P1 = kron(P, np.eye(b))
            target = kron(P, P_L)
            assert np.linalg.norm(P1 @ U1 @ ad(U1) @ P1 - target) < 1e-5
            D = Z @ (np.sqrt(t0) * Q + P)
            g = (
                np.linalg.norm(L @ kron(D, np.eye(b)) @ U1) ** 2
                / np.linalg.norm(D) ** 2
            )
            worst = max(worst, abs(g - ev[0]))
            count += 1
            R = rand(h * r, h * r)
            Sigma = R @ ad(R)
            M = kron(sqrtp(Sigma), np.eye(b)) @ ad(L)
            Pr = M @ np.linalg.pinv(M)
            O = np.zeros_like(M)
            for phi0 in np.linalg.qr(rand(h * r, h * r))[0].T:
                V0 = sqrtp(Sigma, -0.5) @ phi0
                F0 = V0.reshape(h, r)
                L0 = ad(F0) @ w
                K = np.eye(b) - np.linalg.pinv(L0.conj()) @ L0.conj()
                O += kron(np.outer(phi0, phi0.conj()), K)
            close(Pr @ O, O)
            lowchecks += 1
assert worst < 1e-5, worst
print(count, "finite profile sharp witnesses passed")
print(lowchecks, "finite profile orthosum inclusions")
