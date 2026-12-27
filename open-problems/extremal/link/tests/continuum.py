"""Numerical evaluation of the continuum binary and all-label link profiles.
The diagnostic truncates the Fourier series and uses quadrature. No bound in
the paper requires these numerical values.
"""

from math import atan, pi

import numpy as np
from scipy.integrate import quad
from scipy.optimize import brentq, minimize_scalar


def basis(r, Q):
    # Robin at zero, Dirichlet at one.
    x = np.arange(1, Q + 1) * pi
    w = np.array([brentq(lambda z: z + atan(r * z) - t, t - pi / 2, t) for t in x])
    # Embedding u_j(x)=sin(w_j(1-x)) / norm
    n = np.sqrt(0.5 - np.sin(2 * w) / (4 * w))
    u0 = np.sin(w) / n

    def sn(t):
        return t / 2 * np.sinc(t / (2 * pi)) ** 2

    m = sn(w) / n  # integrals
    # integral of (1-2(x+r)/(1+r))*u
    b = -(1 + r) * m + 2 * (np.sin(w) - w * np.cos(w)) / w**2 / n
    b /= 1 + r
    x = w[:, None]
    y = w[None, :]
    S = 0.5 * (sn(x + y) + sn(x - y)) / n[:, None]
    T = S / n[None, :]  # int sin(xz) cos(yz) / (n_x n_y)
    # J u_j = 2(1-cos(w_j(1-x))) / (n_j w_j)-m_j
    J = (
        2 * (m[:, None] / n[None, :] - T) / y
        - np.outer(m, m)
        - np.outer(b, m)
        + np.outer(m, b)
    )
    J = (J - J.T) / 2
    A = -T * y + T.T * x
    a = (2 * r * u0 + 4 * m) / (1 + r)
    A = np.block([[np.zeros((1, 1)), -a[None, :]], [a[:, None], A]])
    J = np.block([[np.zeros((1, 1)), -m[None, :]], [m[:, None], J]])
    return np.r_[0.0, w * w], J, A, m, u0


def binary(r, Q=165, cut=0.0002):
    h, J, A, *_ = basis(r, Q)

    def integrand(t):
        l = np.searchsorted(h * t, 40.0)
        z = np.exp(-h[:l] * t)
        B = z[:, None] * A[:l, :l] * z[None, :]
        W = np.eye(l) + 0.25 * J[:l, :l] @ B
        return 1.0 - np.sqrt(max(0.0, np.linalg.det(W)))

    return (
        cut
        + quad(
            integrand,
            cut,
            15.0,
            epsabs=2e-12,
            epsrel=2e-11,
            points=[0.001, 0.01, 0.1, 1.0],
        )[0]
    )


def all_labels(r, Q=260):
    # Survival from the whole interval equals failure for the two farthest walks.
    # Uses product of the sticky Neumann semigroup with a sign kernel.
    h, J, A, m, u0 = basis(r, Q)
    # Sticky eigenfunctions after the constant one are u_k'/w_k.
    # Normalize in dx + r*delta_0. Pair survival is a wedge product of rows.
    w = np.sqrt(h[1:])
    n = np.sqrt(0.5 - np.sin(2 * w) / (4 * w))
    left = -np.cos(w) / n
    right = -1 / n
    # J u'_j/w_j = (u_j(1)+u_j(0)-2u_j(x))/w_j - r*left_j
    # r*left_j = u_j(0)/w_j; J against the constant equals 1-r-2x
    # Orthogonality: signed integral at the atom is -u0/w rather than -2u0/w.
    # Inner product of constant against J derivative is (-2m-r u_0)/w.
    c = (-2 * m - r * u0) / w
    z = np.sum((right - left) * c / h[1:]) / (1 + r)
    # Inner between nonconstant modes = A_ij / (w_i w_j) by integration by parts.
    B = A[1:, 1:] / (w[:, None] * w[None, :])
    z += np.sum(np.outer(left, right) * B / (h[1:, None] + h[None, 1:]))
    return z


def optimum(f):
    def profile(x):
        return x * x * (1 - x) ** 2 * f(x / (1 - x))

    res = minimize_scalar(
        lambda x: -profile(x),
        bounds=(0.5, 0.75),
        method="bounded",
        options={"xatol": 3e-9},
    )
    return res.x, -res.fun


if __name__ == "__main__":
    for r in (0.0, 0.3, 0.7, 1.0, 1.3, 1.5, 2.0, 5.0, 20.0):
        print(r, binary(r), all_labels(r), flush=True)
    for q in (100, 165):
        print("binary", q, optimum(lambda r: binary(r, q)))
        print("distinct", q, optimum(lambda r: all_labels(r, q)))
