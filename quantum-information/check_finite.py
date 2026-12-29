"""Reproduce the finite reference checks with Python 3 and NumPy.

Run python3 check_finite.py. No files or network access are required.
Matrices are ordered A,R,B before compression and output,R afterwards.
"""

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


def adj(a):
    return a.conj().T


def outer(x):
    return np.outer(x, x.conj())


def gaussian(*shape):
    return rng.standard_normal(shape) + 1j * rng.standard_normal(shape)


def close(x, y, tol=2e-10):
    np.testing.assert_allclose(x, y, atol=tol, rtol=tol)


def trace_a(x, h, r):
    return np.trace(x.reshape(h, r, h, r), axis1=0, axis2=2)


def norm1(x):
    return np.abs(np.linalg.eigvalsh(x)).sum()


def density(d):
    a = gaussian(d, d)
    return a @ adj(a) / np.linalg.norm(a) ** 2


def omega(h):
    return np.eye(h).ravel() / np.sqrt(h)


def filter_rows(h, r, general=False):
    """Return a rectangular L on the support, with L*L = G, and spectral bounds."""
    phi = omega(h)
    if general:
        # A nonflat positive spectrum with a one-dimensional, full-Schmidt kernel.
        pi = np.eye(h * h) - outer(phi)
        gram = pi @ (np.eye(h * h) + 6 * density(h * h)) @ pi
        tr_b = np.trace(gram.reshape((h,) * 4), axis1=1, axis2=3)
        lam, u = np.linalg.eigh(tr_b)
        inv = np.kron((u / np.sqrt(lam)) @ adj(u), np.eye(h))
        g = inv @ gram @ inv
    else:
        g = h / (h * h - 1) * (np.eye(h * h) - outer(phi))
    close(np.trace(g.reshape((h,) * 4), axis1=1, axis2=3), np.eye(h))
    values, vectors = np.linalg.eigh(g)
    close(values[0], 0)
    assert values[1] > 0 and np.linalg.matrix_rank(vectors[:, 0].reshape(h, h)) == h
    rows = np.sqrt(values[1:, None]) * adj(vectors[:, 1:])
    close(adj(rows) @ rows, g)
    # L maps AB to the output. The reference passes through unchanged.
    lift = np.einsum("kab,ij->kiajb", rows.reshape(-1, h, h), np.eye(r))
    return lift.reshape(-1, h * r * h), values[1], values[-1]


def channel(rows, x, h):
    return rows @ np.kron(x, np.eye(h)) @ adj(rows)


def umegaki(p, q):
    a, u = np.linalg.eigh(p)
    b, v = np.linalg.eigh(q)
    assert a.min() > 0 and b.min() > 0
    return a @ (np.log(a) - np.abs(adj(u) @ v) ** 2 @ np.log(b))


def check_reference(h, r, general):
    rows, low, high = filter_rows(h, r, general)
    apply = lambda x: channel(rows, x, h)
    e = low * (h - r)
    for _ in range(3):
        x = gaussian(h * r, h * r)
        x += adj(x).copy()
        assert norm1(apply(x)) + 1e-10 >= (
            e * norm1(x) + (1 - e) * norm1(trace_a(x, h, r))
        )
        p, q = density(h * r), density(h * r)
        dr = umegaki(trace_a(p, h, r), trace_a(q, h, r))
        assert umegaki(apply(p), apply(q)) + 1e-9 >= e * umegaki(p, q) + (1 - e) * dr

    # A random maximally entangled vector on a complex r-plane.
    f = np.linalg.qr(gaussian(h, r))[0]
    p = outer(f.ravel() / np.sqrt(r))
    tau = (np.eye(h * r) - p) / (h * r - 1)
    close(trace_a(p - tau, h, r), 0)
    y, t = apply(p), apply(tau)
    lam, u = np.linalg.eigh(t)
    null = u[:, lam < 1e-11]
    assert null.shape[1] == h - r
    weight = np.trace(adj(null) @ y @ null).real
    assert e - 1e-10 <= weight <= high * (h - r) + 1e-10
    if general:
        return
    close(weight, e)
    # The negative block is large enough that only the kernel accepts.
    x = p - 2 * h * r * (np.eye(h * r) - p)
    close(norm1(apply(x)), e * norm1(x) + (1 - e) * norm1(trace_a(x, h, r)))
    # Outputs commute. Check the logarithmic slope on the support as well.
    close(t @ y, y @ t)
    diag = np.diag(adj(u) @ y @ u).real
    keep = diag > 1e-10
    lam[: h - r] = 0

    def relative(tiny):
        return diag[keep] @ np.log(
            diag[keep] / ((1 - tiny) * lam[keep] + tiny * diag[keep])
        )

    close((relative(1e-20) - relative(1e-12)) / np.log(1e8), e)
    if r in (1, h):
        # Reverse the first input in the pair. Both conventions coincide here.
        close((h * r - 1) * lam + diag, low)
        support = lam > 0
        for order in (1.25, 1.5, 2.0, 3.0):

            def ratio(tiny):
                log_change = np.log1p(tiny * (diag[support] / lam[support] - 1))
                q_minus_one = lam[support] @ np.expm1((1 - order) * log_change)
                return np.log1p(q_minus_one) / ((1 - order) * np.log1p(-tiny))

            close(2 * ratio(5e-11) - ratio(1e-10), e)


def kernel(a, b, order, petz):
    """Two-entry Hessian, scaled by the larger eigenvalue for stability."""
    large = np.maximum(a, b)
    x = np.minimum(a, b) / large
    same = x > 1 - 1e-8
    t = np.log(np.where(same, 0.5, x))
    if petz:
        value = (
            -np.expm1(order * t)
            * np.expm1((1 - order) * t)
            / ((order - 1) * np.expm1(t) ** 2)
        )
    else:
        value = (
            -order * np.expm1((1 / order - 1) * t) / ((order - 1) * np.expm1(t / order))
        )
    return np.where(same, 2 * order / (1 + x), value) / large


def form(base, x, order, petz):
    a, u = np.linalg.eigh(base)
    k = kernel(a[:, None], a[None, :], order, petz)
    return (np.abs(adj(u) @ x @ u) ** 2 * k).sum() / 2


def divergence(p, q, order, petz):
    """Direct normalized divergence, independent of the Hessian calculation."""
    p, q = p / np.trace(p), q / np.trace(q)
    b, v = np.linalg.eigh(q)
    if petz:
        a, u = np.linalg.eigh(p)
        power = a**order @ np.abs(adj(u) @ v) ** 2 @ b ** (1 - order)
    else:
        f = b ** ((1 / order - 1) / 2)
        power = (np.linalg.eigvalsh(f[:, None] * (adj(v) @ p @ v) * f) ** order).sum()
    return np.log(power) / (order - 1)


def perturbation(h, r, s, weights=None):
    """Fixed Schmidt weights, or the earlier moving-vector diagnostic if omitted."""
    e = np.eye(h * r).reshape(h, r, h * r)
    if weights is None:
        m = min(r - 1, h - r)
        v = np.sqrt(1 - (r - 1) * s) * e[0, 0] + np.sqrt(s) * sum(
            e[j, j] for j in range(1, r)
        )
        w = sum(e[r + j, j + 1] for j in range(m)) / np.sqrt(m)
    else:
        pi, omega = weights
        m = min(r, h - r)
        assert len(pi) == r and len(omega) == m and min(pi.min(), omega.min()) > 0
        v = sum(np.sqrt(pi[j]) * e[j, j] for j in range(r))
        w = sum(np.sqrt(omega[j]) * e[r + j, j] for j in range(m))
    close([norm_sq(v), norm_sq(w), np.vdot(v, w)], [1.0, 1.0, 0.0])
    x = np.outer(v, w) + np.outer(w, v)
    close(trace_a(x, h, r), 0)
    return np.eye(h * r) - outer(v) - (1 - s) * outer(w), v, w, x


def norm_sq(x):
    return np.vdot(x, x).real


def check_derivatives(h, r, weights=None):
    rows, c, _ = filter_rows(h, r)
    s, delta, step = 0.12, 0.03, 0.0007
    h0, v, _, x = perturbation(h, r, s, weights)
    base = h0 + delta * outer(v)
    out, y = channel(rows, base, h), channel(rows, x, h)
    for order, petz in ((1.5, True), (2.0, False), (3.0, False)):
        coeff = form(base, x, order, petz)
        close(coeff, kernel(delta, s, order, petz))
        for a, b in ((base, x), (out, y)):

            def approx(t):
                return (
                    divergence(a + t * b, a, order, petz)
                    + divergence(a - t * b, a, order, petz)
                ) / (2 * t * t)

            # Richardson extrapolation cancels the leading even error.
            close(
                (4 * approx(step / 2) - approx(step)) / 3,
                form(a, b, order, petz) / np.trace(a),
                2e-7,
            )
        # Compare the output Hessian at small positive delta with the limit.
        if order in (1.5, 2.0):
            small = 1e-10
            actual = form(channel(rows, h0 + small * outer(v), h), y, order, petz)
            actual /= kernel(small, s, order, petz)
            limit = limiting_ratio(h, r, s, rows, c, 0.5, weights)
            close(actual, limit, 0.0003)


def limiting_ratio(h, r, s, rows, c, gamma, weights=None):
    """Evaluate the spectral sum after taking u and delta to zero."""
    h0, v, w, x = perturbation(h, r, s, weights)
    n = h - r
    m = min(n, r - 1 if weights is None else r)
    u = rows / np.sqrt(c)
    j = np.eye(h)[:, r:]
    ker = u @ np.kron(v[:, None], j)
    y = u @ np.kron(w[:, None], j)
    mat = channel(u, h0, h)
    close(adj(ker) @ ker, np.eye(n))
    close(mat @ ker, 0)
    close(channel(u, x, h) @ ker, y)
    lam, vec = np.linalg.eigh(mat)
    close(lam[:n], 0)
    assert lam[n] > 1e-12
    terms = (s / lam[n:]) ** (1 - gamma) @ np.abs(adj(vec[:, n:]) @ y) ** 2
    close(mat @ y[:, m:], s * y[:, m:])
    # Diagonalization loses relative precision proportional to eps/s at eigenvalue s.
    close(terms[m:], np.ones(n - m), max(2e-10, 32 * np.finfo(float).eps / s))
    assert np.all(terms[:m] > 0)
    return c * terms.sum()


def check_weighted_kernel(h, r, rows, c, weights):
    """Construct the kernel basis and check the inverse limit independently."""
    pi, omega = weights
    n, m = h - r, len(omega)
    h0, v, w, _ = perturbation(h, r, 0.0, weights)
    u = rows / np.sqrt(c)
    vv = u @ np.kron(v[:, None], np.eye(h))
    ww = u @ np.kron(w[:, None], np.eye(h))
    persistent = vv[:, r:]
    y = ww[:, r:]
    g = (y[:, :m] * np.sqrt(pi[:m]) - vv[:, :m] * np.sqrt(omega)) / np.sqrt(
        pi[:m] + omega
    )
    basis = np.column_stack((g, ww[:, :r], ww[:, r + m :]))
    full_kernel = np.column_stack((persistent, basis))
    mat0 = channel(u, h0, h)
    close(adj(full_kernel) @ full_kernel, np.eye(n + h))
    close(mat0 @ full_kernel, 0)
    assert np.count_nonzero(np.linalg.eigvalsh(mat0) < 1e-10) == n + h
    # Compress W to the orthogonal complement of the persistent kernel.
    slope = channel(u, outer(w), h)
    lam = pi[:m] / (pi[:m] + omega)
    diagonal = np.r_[lam, np.ones(h - m)]
    close(adj(basis) @ slope @ basis, np.diag(diagonal))
    close(adj(g) @ y[:, :m], np.diag(np.sqrt(lam)))
    close(basis @ adj(basis) @ y[:, m:], y[:, m:])
    inverse_limit = (basis / diagonal) @ adj(basis)
    for s in (1e-4, 1e-7):
        ev, vec = np.linalg.eigh(mat0 + s * slope)
        close(ev[:n], 0)
        assert ev[n] > s * lam.min() / 2
        approx = (vec[:, n:] * (s / ev[n:])) @ adj(vec[:, n:])
        residual = np.sqrt(norm_sq(approx - inverse_limit) / norm_sq(inverse_limit))
        assert residual < 200 * s
    # Direct spectral sums approach the predicted expression with s decreasing.
    for gamma in (0.25, 0.5, 0.75):
        target = c * (n - m + (lam**gamma).sum())
        small = limiting_ratio(h, r, 1e-8, rows, c, gamma, weights)
        larger = limiting_ratio(h, r, 1e-3, rows, c, gamma, weights)
        assert abs(small - target) <= 0.2 * abs(larger - target) + 1e-6


def optimized_weights(h, r, eps):
    """Positive weights used only after the first three limits."""
    n, m = h - r, min(r, h - r)
    if r <= n:
        pi = np.full(r, eps**2)
        omega = np.full(r, eps)
        pi[0] = 1 - (r - 1) * eps**2
        omega[0] = 1 - (r - 1) * eps
    else:
        pi = np.full(r, eps)
        pi[-1] = 1 - (r - 1) * eps
        omega = np.full(m, 1 / m)
    close([pi.sum(), omega.sum()], [1.0, 1.0])
    assert min(pi.min(), omega.min()) > 0
    return pi, omega


def optimized_ratio(h, r, eps, gamma):
    pi, omega = optimized_weights(h, r, eps)
    n, m = h - r, len(omega)
    lam = pi[:m] / (pi[:m] + omega)
    return h / (h * h - 1) * (n - m + (lam**gamma).sum())


if __name__ == "__main__":
    for h in range(2, 6):
        for r in range(1, h + 1):
            for general in (False, True):
                check_reference(h, r, general)
    print("Umegaki, trace norms and kernel dimensions passed for 2 <= h <= 5, all r.")
    print("Commuting Rényi witnesses passed at r = 1 and r = h.")
    for h, r in ((3, 2), (4, 2), (5, 2), (5, 3)):
        check_derivatives(h, r)
    print("Direct Petz and sandwiched divergences agree with both Hessians.")
    print("Moving-vector diagnostic, gamma = 1/2")
    print("h r   spectral sums at s = 0.03, 0.003, 0.0003, 0.00003      limit")
    for h, r in ((3, 2), (4, 2), (5, 2), (5, 3), (6, 3), (6, 4), (6, 5)):
        rows, c, _ = filter_rows(h, r)
        target = c * max(h - 2 * r + 1, 0)
        vals = [
            limiting_ratio(h, r, s, rows, c, 0.5)
            for s in (0.03, 0.003, 0.0003, 0.00003)
        ]
        assert np.all(np.diff(vals) < 0) and target <= vals[-1] < target + 0.02
        print(h, r, "  ", " ".join(f"{z:11.8f}" for z in vals), f"  {target:11.8f}")

    print("Fixed Schmidt weights followed by optimization, gamma = 1/2")
    print("h r   weight formula at eps = 1e-2, 1e-4, 1e-6, 1e-8       upper bound")
    for h, r in (
        (2, 1),
        (3, 1),
        (3, 2),
        (4, 2),
        (4, 3),
        (5, 2),
        (5, 3),
        (6, 3),
        (6, 4),
        (6, 5),
    ):
        rows, c, _ = filter_rows(h, r)
        pi = np.arange(1.0, r + 1.0)
        other = np.arange(float(min(r, h - r)), 0.0, -1.0)
        weights = pi / pi.sum(), other / other.sum()
        check_derivatives(h, r, weights)
        check_weighted_kernel(h, r, rows, c, weights)
        check_weighted_kernel(h, r, rows, c, optimized_weights(h, r, 0.03))
        for gamma in (0.25, 0.75, 0.5):
            target = c * (h - 2 * r + 2 ** (-gamma)) if 2 * r <= h else 0.0
            vals = [
                optimized_ratio(h, r, eps, gamma) for eps in (1e-2, 1e-4, 1e-6, 1e-8)
            ]
            assert np.all(np.diff(vals) <= 0) and target - 1e-12 <= vals[-1]
            err = (
                (r - 1) * (1e-8 + 1e-8**gamma)
                if 2 * r <= h
                else (h - r) * ((h - r) * 1e-8) ** gamma
            )
            assert vals[-1] - target <= c * err + 1e-12
        print(h, r, "  ", " ".join(f"{z:11.8f}" for z in vals), f"  {target:11.8f}")
