#!/usr/bin/env python3
"""Equal-marginal input pairs, coherent flags and local power kernels.
These finite diagnostics use both outputs of explicit Stinespring isometries.
"""
import os

for name in [
    "OMP_NUM_THREADS",
    "OPENBLAS_NUM_THREADS",
    "VECLIB_MAXIMUM_THREADS",
    "MKL_NUM_THREADS",
]:
    os.environ[name] = "1"
import numpy as np
from math import log

if not __debug__:
    raise SystemExit("Run without -O.")
rng = np.random.default_rng(692713)


def rand(*ds):
    return rng.normal(size=ds) + 1j * rng.normal(size=ds)


def H(a):
    return a.conj().T


def herm(a):
    return (a + H(a)) / 2


def ket(x):
    return np.outer(x, x.conj())


def check(a, b, tol=3e-8):
    np.testing.assert_allclose(a, b, rtol=tol, atol=tol)


def fun(a, f):
    e, U = np.linalg.eigh(herm(a))
    assert min(e) > -2.0e-8
    good = e > 2.0e-12
    return (U[:, good] * f(e[good])) @ H(U[:, good])


def power(a, s):
    return fun(a, lambda v: v**s)


def S(a):
    x = np.linalg.eigvalsh(herm(a))
    assert min(x) > -3.0e-8
    x = x[x > 1e-13]
    return -np.sum(x * np.log(x))


def D(a, b):
    # All instances here have support inclusion.
    return -S(a) - np.trace(a @ fun(b, np.log)).real


def marginal(a, h, r):
    return np.einsum("iaib->ab", a.reshape(h, r, h, r))


def channel(V, M, r):
    # Order of the wire factors is output, environment, input.
    k, l, h = V.shape
    M = M.reshape(h, r, h, r)
    A = np.einsum("uei,irjs,vej->urvs", V, M, V.conj(), optimize=True).reshape(
        k * r, k * r
    )
    B = np.einsum("uei,irjs,ufj->erfs", V, M, V.conj(), optimize=True).reshape(
        l * r, l * r
    )
    return herm(A), herm(B)


def balance(h, r):
    w = rng.uniform(0.25, 1.5, size=r)
    w /= sum(w)
    p = np.zeros((h, r), complex)
    p[np.arange(r), np.arange(r)] = np.sqrt(w)
    P = ket(p)
    eps = 0.6 * min(w / (h - w))
    M = eps * (np.eye(h * r) - P)
    for i in range(r):
        j = ((i + 1) % h) * r + i
        M[j, j] += w[i] - eps * (h - w[i])
    U = np.kron(np.linalg.qr(rand(h, h))[0], np.linalg.qr(rand(r, r))[0])
    p = (U @ p.reshape(-1)).reshape(h, r)
    P = ket(p)
    M = U @ M @ H(U)
    check(marginal(P, h, r), marginal(M, h, r))
    check(P @ M, 0)
    check(np.trace(M), 1.0)
    e, Z = np.linalg.eigh(M)
    assert e[1] > 0.5 * eps and abs(e[0]) < 1e-10
    s = (Z[:, 1:] * np.sqrt(e[1:])).reshape(h, r, h * r - 1)
    return p, P, M, s


def beta(T, Y):
    e, U = np.linalg.eigh(T)
    Q = U[:, e < 1.0e-10]
    return np.trace(H(Q) @ Y @ Q).real


def dephase(Y, n, d):
    y = Y.reshape(n, d, n, d).copy()
    y[:, -1, :, :-1] = 0
    y[:, :-1, :, -1] = 0
    return y.reshape(n * d, n * d)


def test(V, r):
    k, l, h = V.shape
    p, P, M, s = balance(h, r)
    d = h * r
    T, A = channel(V, M, r)
    Y, B = channel(V, P, r)
    C1, C2 = channel(V, np.eye(h * r) - P, r)
    check(beta(C1, Y), beta(T, Y))
    check(beta(C2, B), beta(A, B))
    assert -0.000001 <= beta(A, B) <= 1.000001
    for t in (0.28, 0.037, 0.0011):
        hb = -t * log(t) - (1 - t) * log(1 - t)
        tmix = (1 - t) * M + t * P
        check(D(P, tmix), -log(t))
        check(D(M, tmix), -log(1 - t))
        u = np.concatenate((np.sqrt(1 - t) * s, np.sqrt(t) * p[:, :, None]), axis=2)
        rho = np.einsum("iak,jal->ikjl", u, u.conj()).reshape(h * d, h * d)
        sig = dephase(rho, h, d)
        check(marginal(rho, h, d), marginal(sig, h, d))
        check(D(rho, sig), hb)
        Z = channel(V, rho, d)[0]
        W = channel(V, sig, d)[0]
        check(dephase(Z, k, d), W)
        mix = (1 - t) * A + t * B
        check(D(Z, W), hb - (1 - t) * D(A, mix) - t * D(B, mix))
        check(S(Z), S(mix))
        assert -1e-9 < D(Z, W) < hb + 1e-9


def erasure(h, e):
    V = np.zeros((h + 1, h + 1, h))
    for j in range(h):
        V[j, h, j] = np.sqrt(e)
        V[h, j, j] = np.sqrt(1 - e)
    return V


def rp(rho, sigma, alpha, which):
    if which == "P":
        tr = np.trace(power(rho, alpha) @ power(sigma, 1 - alpha)).real
    else:
        K = power(sigma, (1 - alpha) / (2 * alpha))
        tr = np.sum(np.linalg.eigvalsh(herm(K @ rho @ K)) ** alpha)
    return log(tr) / (alpha - 1)


def kernel(a, b, t, kind):
    if abs(a - b) < 1.0e-12:
        return t / a
    if kind == "P":
        return (a**t - b**t) * (a ** (1 - t) - b ** (1 - t)) / ((1 - t) * (a - b) ** 2)
    s = (1 - t) / t
    return t * (a**s - b**s) / ((1 - t) * (a ** (1 / t) - b ** (1 / t)))


def local():
    total = 0
    for kind, orders in [
        ("P", [0.29, 0.5, 0.75, 1.21, 1.5, 1.91]),
        ("S", [0.5, 0.75, 1.18, 1.5, 2.0, 4.1]),
    ]:
        for alpha in orders:
            for a in [0.5, 0.07, 0.29, 0.77, 0.94]:
                b = 1 - a
                base = np.diag([a, b])

                def fd(t):
                    z = base + np.array([[0, 1j * t], [-1j * t, 0]])
                    return rp(z, base, alpha, kind) / (t * t)

                t = 0.0007
                check((4 * fd(t / 2) - fd(t)) / 3, kernel(a, b, alpha, kind), 1e-6)
                total += 1
    print(
        total,
        "local Petz and sandwiched coefficients from numerical differentiation passed.",
    )


def main():
    count = 0
    for h in (2, 3):
        for r in range(1, h + 1):
            for k, l in [(h, 1), (1, h), (h, 2), (h + 1, h), (h * h, 2)]:
                V = np.linalg.qr(rand(k * l, h))[0].reshape(k, l, h)
                test(V, r)
                count += 1
            for e in [0, 0.23, 0.5, 0.92, 1.0]:
                V = erasure(h, e)
                test(V, r)
                _, P, M, _ = balance(h, r)
                T, A = channel(V, M, r)
                Y, B = channel(V, P, r)
                check(beta(T, Y), e)
                check(beta(A, B), 1 - e)
                count += 1
    print(count, "balanced kernel pairs on complex channels and erasures passed.")
    print(count * 3, "coherent entropy identities and binary flag checks passed.")
    local()


if __name__ == "__main__":
    main()
