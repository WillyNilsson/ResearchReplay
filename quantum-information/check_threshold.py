"""Numerical checks of the Petz compression estimate. Run with Python 3 and NumPy.

The tests also check intermediate estimates for the bound
in the notation of the proof. The additive remainder in J'/J can be 1/16.

Give each eigenvector pair probability equal to its contribution divided by J.
In column j let D and K be as in the proof and put d_j = r - Tr(K^{-1} D).
Ignore zero-weight columns. The protected column formula gives E[d_j] < 1/16
if J'/J < h - 2r + 1/16, and likewise for the rows. Write p_i for the
conditional pair probabilities in that column. Then

    1-d_j <= Tr D / Tr K <= (sum_i p_i/(a_i+b_j)) / Tr K <= max_i p_i.

Thus the probability of missing the chosen column maximum is below 1/16,
and the probability of d_j > 1/7 is below 7/16. The same applies to rows.
By the union bound some pair is maximal in both directions with both losses
at most 1/7. Scale a+b=1. In its column p >= 6/7, K = V + E_R, and

    (6/7) K <= D <= (6/5) V + E_R/2.

For the upper bound write w=w_v+w_0 with w_v along v. The two outer
products divided by t are at most p vv* and (1-p) E, respectively.
Use weighted Cauchy with (5/6)p + 2(1-p) <= 1. Hence E_R <= V. Also
(6/7)(1+Tr E) <= p+(1-p)Tr E gives Tr E <= 1/6. As in the original
proof this gives ||(I-P_L)v||^2 <= 1/6.

Put A=||Zy||, B=||(I-Z*)v||, C=max(A,B). Then |<v,w>|=|<v,Xy>| <=
a A + b B <= C, so C>0 and ||w_0|| <= sqrt((1-p) Tr E / p) C <= C/6.
Splitting y=Zy+(I-Z)y gives

    ||Ey|| <= (Tr E) A + sqrt(Tr E) ||sqrt(E)(I-Z)||_2 <= C/6 + C/2,

where the Hilbert-Schmidt norm is at most B by E_R <= V. The component
of Zy perpendicular to v is w_0 + b Ey, of norm at most 5C/6. Its
parallel component has squared norm at most C^2/6 since Zy is in F x R.
Thus A^2 <= (31/36) C^2. The swapped row gives the same bound on B^2,
a contradiction. No dimension-dependent estimate of Tr(VY) is needed.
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


rng = np.random.default_rng(20261230)
norm = np.linalg.norm


def adj(a):
    return a.conj().T


def outer(v):
    return np.outer(v, v.conj())


def gaussian(*shape):
    return rng.standard_normal(shape) + 1j * rng.standard_normal(shape)


def unitary(n):
    return np.linalg.qr(gaussian(n, n))[0]


def close(x, y, tol=4e-9):
    np.testing.assert_allclose(x, y, atol=tol, rtol=tol)


def ordered(x, y):
    """Check x <= y in Loewner order, with a roundoff allowance."""
    z = y - x
    close(z, adj(z), 2e-8)
    assert np.linalg.eigvalsh(z).min() >= -2e-8 * max(1.0, norm(x), norm(y))


def ptr(x, r):
    return np.trace(x.reshape(len(x) // r, r, len(x) // r, r), axis1=0, axis2=2)


def gram(u, weights):
    return (u * weights) @ adj(u)


def forms(m, n, x):
    a, v = np.linalg.eigh(m)
    b, y = np.linalg.eigh(n)
    coeff = adj(v) @ x @ y
    weight = a[:, None] + b[None, :]
    return np.abs(coeff) ** 2 / weight, v @ (coeff / weight) @ adj(y)


def jvalue(m, n, x):
    return forms(m, n, x)[0].sum()


class Compression:
    """Bell isometry U and a basis P for its orthogonal complement in ARB."""

    def __init__(self, h, r):
        self.h, self.r, self.c = h, r, h / (h * h - 1)
        bell = np.eye(h) / np.sqrt(h)
        self.u = np.einsum("ab,ij->aibj", bell, np.eye(r)).reshape(h * r * h, r)
        ab = np.linalg.qr(bell.reshape(-1, 1), mode="complete")[0][:, 1:]
        self.p = np.einsum("abk,ij->aibkj", ab.reshape(h, h, -1), np.eye(r))
        self.p = self.p.reshape(h * r * h, -1)
        close(self.u @ adj(self.u) + self.p @ adj(self.p), np.eye(h * r * h))

    def prime(self, x):
        return adj(self.p) @ np.kron(x, np.eye(self.h)) @ self.p

    def channel(self, x):
        return self.c * self.prime(x)


def column_checks(obj, m, n, z, x, direct):
    """Independently evaluate the compressed inverse and the protected columns."""
    h, r, u, p = obj.h, obj.r, obj.u, obj.p
    size = h * r
    a, left = np.linalg.eigh(m)
    b, right = np.linalg.eigh(n)
    mp, np_, xp = map(obj.prime, (m, n, x))
    pairs = np.abs(adj(left) @ x @ right) ** 2 / (a[:, None] + b[None, :])
    zfull = np.kron(np.eye(h), z)
    protected, losses, missed, tight = 0.0, 0.0, 0.0, 0
    for j, y in enumerate(right.T):
        t = pairs[:, j].sum()
        if t <= 1e-14 * pairs.sum():
            continue
        # Normalize the largest pair's eigenvalue sum to one.
        i = pairs[:, j].argmax()
        prob = pairs[i, j] / t
        v = left[:, i]
        scale = a[i] + b[j]
        inv = gram(left, scale / (a + b[j]))
        w = inv @ (x @ y) / scale
        close(w, zfull @ y - (b[j] / scale) * (inv @ y))
        k = ptr(inv, r)
        basis, singular, _ = np.linalg.svd(y.reshape(h, r), full_matrices=True)
        rank = np.count_nonzero(singular > 1e-9)
        ell = basis[:, rank:]
        pl = np.kron(ell @ adj(ell), np.eye(r))
        cols = adj(p) @ np.kron(y[:, None], ell.conj())
        close(adj(cols) @ cols, np.eye(h - rank))
        close(np_ @ cols, b[j] * cols, 2e-8)
        # Direct inverse of the compressed matrix versus the rank-r correction.
        inv_full = np.kron(inv, np.eye(h))
        close(adj(u) @ inv_full @ u, k / h)
        corrected = inv_full - inv_full @ u @ np.linalg.solve(k / h, adj(u) @ inv_full)
        inv_prime = np.linalg.inv((mp + b[j] * np.eye(len(mp))) / scale)
        close(corrected, p @ inv_prime @ adj(p), 2e-8)
        xp_cols = xp @ cols
        kept = np.vdot(xp_cols, inv_prime @ xp_cols).real / scale
        t0 = t / scale
        d = ptr(outer(pl @ w), r) / t0
        loss = np.trace(np.linalg.solve(k, d)).real
        close(kept, (h - rank - loss) * t, 2e-8)
        gap = r - loss
        protected += kept
        losses += t * gap
        missed += t * (1 - prob)
        ordered(d, k)
        ordered((1 - gap) * k, d)
        assert np.trace(d).real <= (prob + 3e-9) * np.trace(k).real

        # Check the operator inequalities before imposing any small-loss premise.
        vv, yy = ptr(outer(v), r), ptr(outer(y), r)
        e = inv - outer(v)
        er = ptr(e, r)
        w0 = w - np.vdot(v, w) * v
        ordered(outer(w0) / t0, (1 - prob) * e)
        ordered(e, h * np.kron(np.eye(h), er))
        ordered(d, (1 + 2 * size**2) * vv + (1 + 1 / (2 * size**2)) * (1 - prob) * er)
        comp = np.eye(size) - pl
        ordered(ptr(comp @ inv @ comp, r), k - d)
        q = np.sqrt(max(0.0, np.trace(vv @ yy).real))
        a0, b0 = norm(zfull @ y), norm(v - adj(zfull) @ v)
        assert q <= a0 + b0 + 1e-9 and abs(np.vdot(v, y)) <= np.sqrt(r) * q + 1e-9
        cap = max(a0, b0)
        assert abs(np.vdot(v, w)) <= cap + 1e-8
        if prob >= 6 / 7:
            ordered(d, 1.2 * vv + er / 2)
        if gap <= 1 / 7:
            tight += 1
            assert prob >= 6 / 7 - 1e-8
            ordered(er, vv)
            assert np.trace(e).real <= 1 / 6 + 1e-8
            assert norm(comp @ v) ** 2 <= 1 / 6 + 1e-8
            assert norm(w0) <= cap / 6 + 1e-8
            assert norm(e @ y) <= a0 / 6 + b0 / 2 + 1e-8
            assert a0 * a0 <= 31 * cap * cap / 36 + 1e-8
    total = pairs.sum()
    assert missed <= losses + 3e-8 * total
    assert (h - 2 * r) * total + losses <= protected + 3e-8 * total
    assert protected <= direct + 3e-8 * total
    return tight


def compression_check(obj, m, n, z, centered=False):
    h, r = obj.h, obj.r
    zz = np.kron(np.eye(h), z)
    x = m @ zz + zz @ n - n
    mp, np_, xp = map(obj.prime, (m, n, x))
    j, jp = jvalue(m, n, x), jvalue(mp, np_, xp)
    assert jp >= (h - 2 * r + 1 / 16 - 1e-8) * j
    swap = np.eye(r) - adj(z)
    swap_full = np.kron(np.eye(h), swap)
    close(n @ swap_full + swap_full @ m - m, -adj(x))
    close(jvalue(np_, mp, -adj(xp)), jp)
    tight = column_checks(obj, m, n, z, x, jp)
    tight += column_checks(obj, n, m, swap, -adj(x), jp)
    for factor in (0.015, 47.0):
        close(jvalue(factor * m, factor * n, factor * x) / factor, j, 2e-8)
        close(jvalue(factor * mp, factor * np_, factor * xp) / factor, jp, 2e-8)
    if centered:
        mr, nr = ptr(m, r), ptr(n, r)
        close(ptr(x, r), 0)
        close(obj.c * ptr(mp, r), mr)
        close(obj.c * ptr(np_, r), nr)
        marginal = jvalue(mr, nr, mr)
        close(jvalue(m, n, m) - marginal, j)
        close(obj.c * jvalue(mp, np_, mp) - marginal, obj.c * jp)
    return tight


def random_and_centered(h, r):
    obj = Compression(h, r)
    size = h * r
    compression_check(obj, np.eye(size), np.eye(size), np.eye(r) / 2, centered=True)
    for trial in range(3):
        u = unitary(size)
        # Include product eigenvectors with rank-deficient Schmidt supports.
        v = np.kron(unitary(h), unitary(r)) if trial == 1 else unitary(size)
        m = gram(u, np.geomspace(0.01, 1.0, size))
        n = gram(v, np.geomspace(0.03, 1.0, size))
        m = m / np.trace(m).real
        n = n / np.trace(n).real * (0.05, 1.0, 23.0)[trial]
        compression_check(obj, m, n, gaussian(r, r))
        mr, nr = ptr(m, r), ptr(n, r)
        _, w = forms(mr, nr, mr)
        close(mr @ w + w @ nr, mr)
        compression_check(obj, m, n, np.eye(r) - w, centered=True)


def near_loss(h, r):
    """One column nearly saturates the loss bound, while the swapped row cannot."""
    e = np.eye(h * r).reshape(h, r, -1)
    v = sum(e[j, j] for j in range(r)) / np.sqrt(r)
    y = sum(e[r + j, j] for j in range(r)) / np.sqrt(r)
    y = np.sqrt(1 - 0.08**2) * y + 0.08 * v
    # Rotate to avoid accidental reliance on real Schmidt coordinates.
    rotation = np.kron(unitary(h), unitary(r))
    v, y = rotation @ v, rotation @ y
    m = 1e5 * np.eye(h * r) - (1e5 - 0.5) * outer(v)
    n = 1.7 * np.eye(h * r) - 1.2 * outer(y)
    tight = compression_check(Compression(h, r), m, n, 1e-6 * gaussian(r, r))
    assert tight > 0
    return tight


def power(x, y, alpha):
    """Petz power, testing support inclusion before using negative exponents."""
    a, u = np.linalg.eigh(x)
    b, v = np.linalg.eigh(y)
    keep_a, keep_b = a > 1e-12, b > 1e-12
    assert norm(adj(v[:, ~keep_b]) @ x) < 1e-10
    return (
        a[keep_a] ** alpha
        @ np.abs(adj(u[:, keep_a]) @ v[:, keep_b]) ** 2
        @ b[keep_b] ** (1 - alpha)
    )


def singular_check(h, r):
    obj = Compression(h, r)
    d = h * r
    # Restrict the reference as well as the signal for a simultaneous kernel.
    rr = r - 1 if r > 1 else 1
    frame = np.kron(unitary(h)[:, : h - 1], unitary(r)[:, :rr])
    k = frame.shape[1]
    q = gram(frame, np.arange(1, k + 1, dtype=float))
    q /= np.trace(q).real
    p = outer(frame @ unitary(k)[:, 0])
    white = np.eye(d) / d
    close(obj.channel(white), np.eye((h * h - 1) * r) / ((h * h - 1) * r))
    for alpha in (1.01, 1.5, 1.99):
        values = []
        for mix in (0.0, 0.005, 1e-6):
            x, y = (1 - mix) * p + mix * white, (1 - mix) * q + mix * white
            a, b, g = (
                power(f(x), f(y), alpha)
                for f in (lambda z: z, obj.channel, lambda z: ptr(z, r))
            )
            coeff = obj.c * (h - 2 * r + 1 / 16)
            assert b - g + 1e-8 >= coeff * (a - g)
            assert np.log(b / g) + 1e-8 >= coeff * np.log(a / g)
            values.append(np.array([a, b, g]))
        assert norm(values[-1] - values[0]) <= 0.01 * norm(values[1] - values[0]) + 1e-8


def above_half(h, r):
    """Petz 3/2 local ratios above half, evaluated without tiny eigenspace divisions."""
    obj = Compression(h, r)
    m = h - r
    if not m:
        # The qubit's first vanishing case uses the commuting witness directly.
        bell = outer(np.eye(h).ravel() / np.sqrt(h))
        tau = (np.eye(h * r) - bell) / (h * r - 1)
        p, q = obj.channel(tau), obj.channel(bell)
        close(ptr(tau - bell, r), 0)
        vals = [
            2 * np.log(power(p, (1 - t) * p + t * q, 1.5)) / (-np.log1p(-t))
            for t in (0.01, 0.001, 0.0001, 0.00001)
        ]
        assert np.all(np.diff(vals) < 0) and 0 < vals[-1] < 0.001
        return np.array(vals)
    e = np.eye(h * r).reshape(h, r, -1)
    w = sum(e[r + i, i + 1] for i in range(m)) / np.sqrt(m)
    y = adj(obj.p) @ np.kron(w[:, None], np.eye(h)[:, r:])
    vals = []
    for s in (0.03, 0.003, 0.0003, 0.00003):
        v = np.sqrt(1 - (r - 1) * s) * e[0, 0] + np.sqrt(s) * sum(
            e[j, j] for j in range(1, r)
        )
        base = np.eye(h * r) - outer(v) - (1 - s) * outer(w)
        lam, u = np.linalg.eigh(obj.prime(base))
        close(lam[:m], 0)
        assert lam[m] > 1e-12
        vals.append(
            obj.c * np.sqrt(s / lam[m:]) @ (np.abs(adj(u[:, m:]) @ y) ** 2).sum(axis=1)
        )
    assert np.all(np.diff(vals) < 0) and vals[-1] < 0.02
    return np.array(vals)


if __name__ == "__main__":
    for h, r in ((2, 1), (3, 1), (4, 2), (5, 2), (6, 3)):
        random_and_centered(h, r)
    print(
        "Compressed inverses, protected columns, both row orders and centering passed."
    )
    count = sum(near_loss(h, r) for h, r in ((2, 1), (4, 2), (6, 3)))
    print(f"Checked {count} columns with loss deficit at most 1/7.")
    for h, r in ((3, 1), (4, 2), (5, 2), (6, 3)):
        singular_check(h, r)
    print("Singular Petz powers and white regularization passed at 1.01, 1.5, 1.99.")
    for h, r in ((2, 2), (3, 2), (4, 3), (5, 3)):
        print(
            f"Above half, h={h}, r={r}, decreasing local ratios",
            " ".join(f"{v:.7f}" for v in above_half(h, r)),
        )
