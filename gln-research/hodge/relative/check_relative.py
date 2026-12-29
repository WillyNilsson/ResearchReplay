"""Finite models for relative.tex. No test here constructs a Chow motive."""
from itertools import product
from random import Random

from sympy import Matrix, Rational, binomial, eye, zeros


def gram(p, seed):
    """Two bottom channels, an indefinite symmetric form, and an adjoint shift."""
    rng = Random(seed)
    n = 2 * (p + 1)
    I = eye(n)
    channels = [I[:, 2*i:2*i+2] for i in range(p+1)]
    blocks = [zeros(2)] * p + [eye(2)]
    for _ in range(p + 1):
        a, b, c = [rng.randint(-7, 7) for _ in range(3)]
        blocks.append(Matrix([[a, b], [b, c]]))

    def hankel(start):
        return Matrix.vstack(*(Matrix.hstack(*blocks[i+start:i+p+1+start])
                               for i in range(p+1)))

    H = hankel(0)
    B = H.inv() * hankel(1)
    assert B.T * H == H * B
    R = channels[0] * channels[0].T * H
    for j in range(p + 1):
        assert R * B**j * R == (R if p == j else zeros(n))
    D = R * B**p
    assert D * D == D and D * R == R
    J = zeros(n)
    for i in range(p+1):
        J += channels[i] * channels[p-i].T
    U = Matrix.hstack(*(B**i * D * channels[0] for i in range(p + 1)))
    V = Matrix.vstack(*(channels[0].T * R * B**(p-j) for j in range(p+1)))
    assert V == J * U.T * H
    G = V * U
    T = G - I
    assert T**(p+1) == zeros(n)
    P = sum((binomial(Rational(-1, 2), i) * T**i for i in range(p+1)), zeros(n))
    A, C = U * P, P * V
    assert C * A == I and C == J * A.T * H
    assert A.T * H * A == J
    projectors = [A[:, i] * C[i, :] for i in range(n)]
    assert sum(projectors, zeros(n)) == I
    for i in range(n):
        opposite = 2*(p-i//2)+i%2
        assert projectors[i].T * H == H * projectors[opposite]
        for j in range(n):
            assert projectors[i] * projectors[j] == (projectors[i] if i == j else zeros(n))
    # A companion shift need not live in a faithful bottom Chow corner.
    # This model tests only the identities used for orthogonalization.


def cuts():
    count = 0
    for d, e in product(range(13), repeat=2):
        for s in range(-d, d+1):
            if s < d-2:
                continue
            for t in range(-e, e+1):
                if t > -e+2:
                    continue
                for gap in range(1, 24):
                    assert (d-s+e+t-gap)//2 <= 1
                    count += 1
    return count


if __name__ == "__main__":
    for length, trial in product(range(1, 9), range(6)):
        gram(length-1, 100*length+trial)
    print("48 two-channel self-dual Gram tests")
    print(cuts(), "integer cut bounds")
