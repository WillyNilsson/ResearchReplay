#!/usr/bin/env python3
"""Check the cubic Abel obstruction and its simple residue on a square torus.

Run with Python 3 and NumPy:  python3 check_cubic.py
No files are read or written.  The printed errors should decay linearly.

The limiting configuration p = a*r has eleven sign lifts, ten with
independent normals (the rows of A) and one extra lift v.  Every signed
sum equals 57*r on the cover, so the auxiliary exponent lambda is zero.
Write Sigma for Weierstrass sigma, b_i for the mobile zeros and delta_hk
for displacements from the four half-periods h.  The section is

  g(z) = product_i Sigma(z-b_i) / Sigma(z)^m
         * product_{h,k} [Sigma(z-h-delta_hk) / Sigma(z-h)].

With c = 1/(2*t) and first entry exp(c*z)*g(z), this script checks

  (1) the cubic term at fixed positions,
  (2) the same term at the perturbed intersection of the first ten lifts,
  (3) the simple residue of that cubic term at p_10 = 1 mod the lattice.

For each sign row s, theta_s is the sum of b_i-s_i*P_i and all delta_hk.
At P=p the normalized difference (theta_v - u @ theta_A)/t^3 should
converge to cubic(p,n). At P shifted to satisfy the ten Abel constraints
A @ (P-p) + theta_A = 0, the extra constraint divided by t^3 should
approach the same limit. Both tests solve the mobile zero and odd jet
equations directly without using the cubic coefficients in the updates.

This example checks only the local calculation. Its sign matrix has
short relations and does not model the random matrix estimates.
"""

from itertools import product

import numpy as np
from numpy import pi

a = np.array([2, 4, 7, 11, 12, 21, 23, 24, 26, 51])
m = len(a)
signs = np.array([[1 if ch == "+" else -1 for ch in row] for row in (
    "++++-++--+",
    "+++-+++++-",
    "-++-++-+-+",
    "--+-+-+-++",
    "-----+++-+",
    "--++---+++",
    "+-+-+-++-+",
    "+-+-++--++",
    "++--+--+++",
    "---+++-+-+",
    "+--++++++-",
)])
A, v = signs[:-1], signs[-1]
u = np.array([0, 1, -1, 0, 0, 0, 0, 0, 0, 1])
K = np.outer(v, v) - A.T @ np.diag(u) @ A
contrast = np.append(-u, 1)  # value on v minus u-weighted values on A
p = a * (0.018345 + 0.00691j)
half = np.array([0, 0.5, 0.5j, 0.5 + 0.5j])
half_diff = half[:, None] - half
steps = (1e-4, 5e-5, 1e-5, 2e-6, 1e-6)


# Fourier series for periods 1 and i.  On the centered square the tail
# decays at least as fast as a polynomial times exp(-pi*j).
j = np.arange(1, 19)
fourier = np.exp(-2*pi*j) / (1 - np.exp(-2*pi*j))
G4 = pi**4 * (1 + 240*np.sum(j**3 * fourier)) / 45
G8 = 3*G4**2 / 7


def zeta(z, second=False):
    """Weierstrass zeta, or its second derivative when second is true."""
    z = np.asarray(z, dtype=complex)
    period = np.rint(z.real) + 1j*np.rint(z.imag)
    y = z - period
    modes = fourier * np.sin(2*pi*y[..., None]*j)
    if second:
        cot_term = 2*pi**3 / (np.tan(pi*y)*np.sin(pi*y)**2)
        return cot_term - 16*pi**3*np.sum(j**2*modes, axis=-1)
    return (pi*np.conj(period) + pi*y + pi/np.tan(pi*y)
            + 4*pi*np.sum(modes, axis=-1))


def regular(x, second=False):
    """Regular part of zeta or its second derivative, for small x.

    The next terms have orders x^11 and x^9, respectively.  Evaluating
    by series avoids subtracting two quantities of size 2/abs(x)^3.
    """
    if np.max(np.abs(x)) > 0.002:
        raise ArithmeticError("Displacement outside the local series range")
    if second:
        return -6*G4*x - 42*G8*x**5
    return -G4*x**3 - G8*x**7


def off_diagonal_sum(grid, second=False):
    """Row sums omitting the diagonal before evaluating any poles."""
    n = grid.shape[-1]
    entries = grid[..., ~np.eye(n, dtype=bool)]
    entries = entries.reshape(grid.shape[:-2] + (n, n-1))
    return zeta(entries, second).sum(axis=-1)


def mobile_at_half(b, second=False):
    """Sum zeta(h-b_i) - m*zeta(h), using the regular part at h=0."""
    out = zeta(half[:, None] - b[..., None, :], second).sum(axis=-1)
    out[..., 1:] -= m*zeta(half[1:], second)
    return out


def cubic(positions, n):
    """Predicted signed combination of R_s at fixed positions."""
    xi = signs * positions
    D = (off_diagonal_sum(xi[:, :, None] - xi[:, None, :])
         - zeta(xi[:, :, None] + xi[:, None, :]).sum(axis=-1))
    d = mobile_at_half(xi)
    M = n*(n+1)//2
    # These are ordinary squares, not absolute squares.
    return contrast @ ((D**2).sum(axis=1) + 8*M*(d**2).sum(axis=1))


def mobile_step(t, xi, b, w, roots):
    """Solve 1+t*(L(xi_i)+L(-xi_i)) = 0 for w_i=b_i-xi_i.

    Here L=g'/g.  Remove the singular term -1/w_i before iterating.
    Each cluster uses 2*h in the lattice to combine its two zeta terms.
    """
    x = xi[:, :, None]
    rest = (regular(-w) + off_diagonal_sum(x - b[:, None, :])
            - zeta(x + b[:, None, :]).sum(axis=-1))
    for delta in roots:
        y = x - half
        rest += (zeta(y - delta[:, None, :])
                 - zeta(y + delta[:, None, :])).sum(axis=-1)
    return t / (1 + t*rest)


def log_jet(b, roots, second=False):
    """First or third log derivative after removing local poles and roots."""
    result = mobile_at_half(b, second)
    base = off_diagonal_sum(half_diff, second)
    for delta in roots:
        result += regular(-delta, second)
        result += off_diagonal_sum(half_diff - delta[:, None, :], second) - base
    return result


def cluster_step(t, b, roots):
    """Solve the cleared odd jet equations for n=1 or n=2.

    Locally the cleared section is Q(x)*exp(c*x)*F(x).  Put
    T=c+(log F)'(0), J=(log F)'''(0). For Q=x-delta we need delta=1/T.
    For Q=x^2-S*x+P the x and x^3 equations give S=T*P and
    P=3*T/(T^3-J/2).  The second log derivative drops out exactly.
    """
    T = 1/(2*t) + log_jet(b, roots)
    if len(roots) == 1:
        return (1/T,)
    J = log_jet(b, roots, second=True)
    P = 3*T / (T**3 - J/2)
    S = T*P
    gap = np.sqrt(S**2 - 4*P)
    gap = np.where(gap.imag < 0, -gap, gap)  # consistent labeling
    return ((S + gap)/2, (S - gap)/2)


def solve(t, n, move):
    """Iterate all eleven lifts.  The leading axis indexes the signs."""
    shift = np.zeros(m, dtype=complex)
    w = np.full(signs.shape, t, dtype=complex)
    unit = np.full((len(signs), len(half)), t, dtype=complex)
    if n == 1:
        roots = (2*unit,)
    else:
        roots = ((3+1j*np.sqrt(3))*unit, (3-1j*np.sqrt(3))*unit)
    for _ in range(40):
        xi = signs*(p + shift)
        b = xi + w
        new_w = mobile_step(t, xi, b, w, roots)
        new_roots = cluster_step(t, b, roots)
        # Total displacement of zeros from the signed positions and h's.
        theta = new_w.sum(axis=1) + sum(d.sum(axis=1) for d in new_roots)
        new_shift = np.linalg.solve(A, -theta[:-1]) if move else shift
        changes = [new_w - w, new_shift - shift]
        changes.extend(x-y for x, y in zip(new_roots, roots))
        change = max(np.max(np.abs(x)) for x in changes)
        shift, w, roots = new_shift, new_w, new_roots
        if change < 5e-14*t:
            break
    else:
        raise ArithmeticError("The fixed point iteration did not converge")

    if move:
        # The first ten Abel constraints vanish.  Read the eleventh
        # directly rather than taking the weighted combination.
        residual = signs @ shift + theta
        if np.max(np.abs(residual[:-1])) > 2e-12*t:
            raise ArithmeticError("Large residual on the selected lifts")
        return residual[-1] / t**3
    return (contrast @ theta) / t**3


def check_linear(scale, errors):
    """Allow for higher terms at the coarsest scale and for roundoff."""
    ratios = np.asarray(errors) / np.asarray(scale)
    if not (np.all(np.isfinite(ratios)) and np.min(ratios) > 0
            and np.max(ratios) < 1.35*np.min(ratios) and errors[-1] < 2e-3):
        raise ArithmeticError("Expected first-order error decay")


def check(n):
    print(f"\nAll four weights n = {n}")
    target = cubic(p, n)
    print(f"Predicted cubic coefficient     {target:.9f}")
    print("       t       fixed error     moving error       moving coefficient")
    fixed_errors, moving_errors = [], []
    for t in steps:
        fixed = solve(t, n, move=False)
        moving = solve(t, n, move=True)
        ef = abs((fixed - target)/target)
        em = abs((moving - target)/target)
        fixed_errors.append(ef)
        moving_errors.append(em)
        print(f"{t:8.1e}      {ef:12.5e}     {em:12.5e}       {moving:.6f}")
    check_linear(steps, fixed_errors)
    check_linear(steps, moving_errors)

    # At r=1/51 the final point is 1, a lattice point.  In the test
    # below the local coordinate is eps=p_10-1, not r-1/51.
    others = a[:-1] / a[-1]
    Z = zeta(others) - pi*np.conj(others)
    M = n*(n+1)//2
    residue = (2 + 16*M)*(K[-1, :-1] @ Z)
    print(f"Predicted simple residue        {residue.real:.9f}")
    print("     eps    relative error       eps times cubic coefficient")
    epsilons = (1e-3, 1e-4, 1e-5, 1e-6)
    errors = []
    for eps in epsilons:
        value = eps*cubic(a*((1+eps)/a[-1]), n)
        error = abs((value - residue)/residue)
        errors.append(error)
        print(f"{eps:8.1e}      {error:12.5e}       {value.real:.9f}")
    check_linear(epsilons, errors)


def main():
    all_lifts = {s for s in product((-1, 1), repeat=m) if np.dot(s, a) == 57}
    if (all_lifts != set(map(tuple, signs)) or round(np.linalg.det(A)) != 29184
            or not np.array_equal(u @ A, v) or u.sum() != 1):
        raise ArithmeticError("Incorrect sign data")
    np.testing.assert_allclose(zeta(half[1:]), pi*np.conj(half[1:]), atol=1e-13)
    print("Square torus, 10 pairs, 11 sign lifts, det(A) = 29184")
    print("Errors are relative to the predicted coefficient or residue.")
    for n in (1, 2):
        check(n)
    print("\nPASS: cubic and residue errors decay linearly for both choices.")


if __name__ == "__main__":
    main()

