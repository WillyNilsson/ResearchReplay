#!/usr/bin/env python3
"""Exact scalar checks and adversarial examples for the simultaneous roof proof.

This exercises inequalities in the construction. It does not evaluate arbitrary
convex roofs and it does not certify the continuous families.
"""
if not __debug__:
    raise SystemExit("Run with assertions enabled.")
from fractions import Fraction as Q
import math
import numpy as np


def exact_constants():
    count = 0
    for G in (Q(1), Q(1, 2), Q(1, 8), Q(1, 53)):
        beta = 1 - G / 8
        g = G**2 / 32
        assert 1 / beta - 1 <= G / 7
        assert G / 2 <= G - (1 / beta - 1) - (G / 8) / beta
        # Square the desired inequality with a positive right side.
        t = G / 16
        eps = t * t
        # (sqrt(1-eps)-t)^2 = 1-2t sqrt(1-eps).
        assert (1 - eps) * (2 * t) ** 2 <= (G / 8) ** 2
        for q in (4, 9, 16):
            p = 1 - G / 8 + G / (8 * q)
            assert p * beta >= 1 - G / 4
            lam = G / 8
            # Diagonal of inverse of the Gram matrix of reciprocal directions.
            a = lam * (q - (q - 1) * lam) / (q - 1 - (q - 2) * lam)
            assert a > lam and a * (G / 4) / (1 - G / 4) > g
            for m in (1 + q * (q + 1), 1 + q * (2 * q + 1), 1 + q * (4 * q + 1)):
                D = (m - 1).bit_length()
                levels = [m]
                while levels[-1] > 1:
                    levels.append((levels[-1] + 1) // 2)
                assert len(levels) == D + 1
                for V in (
                    [Q(0)] + [Q(1)] * D,
                    [Q(0)] + [Q(i % 2) for i in range(D)],
                    [Q(i, D) for i in range(D + 1)],
                ):
                    v = sum(
                        g ** (D - i) * (g * (1 - V[i - 1]) - (1 - V[i]))
                        for i in range(1, D + 1)
                    )
                    assert v == g**D - (1 - V[D])
                epsilon = G**2 / (512 * 4 * q)
                tail = Q(1, 4 * m) * (epsilon / (8 * q**3)) ** D
                L = tail / (32 * (m - 1))

                def ln(v):
                    return math.log(v.numerator) - math.log(v.denominator)

                N = math.ceil(1 + 8 / float(G) * ln(8 / (G * L**2 * g**D)))
                assert Q(1, 2 * N) <= G / 8
                assert (N - 1) * math.log(float(beta)) <= ln(
                    G * L**2 * g**D / 8
                ) + 1e-12
                R0 = G * L**2 * g**D / (4 * N)
                root = tail * R0 / 1024
                assert 10 * root**2 / tail <= R0 / 8 and 16 * root <= R0 / 8
                count += 1
    return count


def slope_tests():
    rng = np.random.default_rng(1085316)
    count = 0
    # Piecewise-linear monotone slopes with abrupt jumps, including one at the end.
    for G in (1, 0.5, 0.25, 0.125, 0.05):
        for L in (1e-6, 1e-10):
            g = G * G / 32
            D = 5
            N = math.ceil(1 + 8 / G * math.log(8 / (G * L * L * g**D)))
            t = L / (2 * N)
            beta = 1 - G / 8
            p = beta ** np.arange(N)
            p /= p.sum()
            for j in (0, 1, N // 5, N // 2, N - 1, N):
                for v in (0.0, 0.4, 1.0):
                    h = np.full(N + 1, L * (1 - v))
                    h[j:] = 1 / L
                    H = p @ h[:-1]
                    left = t * (G * H - p @ np.diff(h) - (t / L) * (p @ h[1:]))
                    middle = t * G * H / 2 - 2 * t * beta ** (N - 1) / L
                    right = t * G * L / 2 * (1 - v - g**D / 2)
                    assert left >= middle - 1e-14 * max(abs(left), abs(middle))
                    assert middle >= right - 1e-14 * max(abs(right), abs(middle))
                    count += 1
            q = 9
            for _ in range(12):
                a, b = rng.choice(np.arange(1, q + 1), size=2, replace=False)
                U = np.array([[1.0, 1.0], [a / q, b / q]])
                U /= np.linalg.norm(U, axis=0)
                assert np.linalg.eigvalsh(U @ U.T)[0] >= 1 / (8 * q * q)
    return count


def flag_inequalities():
    count = 0
    for h in (2, 3, 7, 17, 100):
        for eps in (1.0, 0.25, 0.04, 1e-6):
            for K in (1.0, 2.0, 10.0):
                x = eps / (3 * K)
                assert K * (2 * x + x * x) <= eps * (1 + 1e-14)
                u = (eps / 16) ** 2
                assert 6 * math.sqrt(u) + 5 * u * math.log(h) <= eps * math.log(h)
                count += 1
    return count


if __name__ == "__main__":
    print(
        exact_constants(),
        "parameter and telescoping tests,",
        slope_tests(),
        "slope tests,",
        flag_inequalities(),
        "core bounds passed.",
    )
