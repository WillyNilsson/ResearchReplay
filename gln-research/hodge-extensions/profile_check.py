"""Finite checks for profile.tex. No packages needed.
All dimension and rank computations are integral. Gaussian comparisons
are numerical illustrations and do not enter any assertion.
"""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import erfc, pi, sqrt


def power(letters, length, weights_mod=0):
    data = Counter({(0, 0): 1})
    degrees = [1]
    n = max(i for i, _ in letters) // 2
    for m in range(1, length + 1):
        next_data = Counter()
        for (r, w), count in data.items():
            for i, j in letters:
                next_data[r + i, ((w+j) % weights_mod if weights_mod else w+j)] += count
        data = next_data
        old, degrees = degrees, [0] * (2*n*m+1)
        for k, c in enumerate(old):
            for i, _ in letters:
                degrees[i+k] += c
        assert sum(degrees) == len(letters)**m == sum(data.values())
        mass = [0] * len(degrees)
        overlap = [0] * len(degrees)
        discrepancy = [0] * len(degrees)
        invariant = [0] * len(degrees)
        for (r, w), count in data.items():
            j = (-w % weights_mod if weights_mod else -w)
            assert data[2*m*n-r, j] == count
            dual = data[r, j]
            mass[r] += count
            overlap[r] += min(count, dual)
            discrepancy[r] += max(count-dual, 0)
            if w == 0:
                invariant[r] += count
            if not weights_mod:
                assert (r-w) % 2 == 0
        assert mass == degrees
        assert all(mass[r] == discrepancy[r]+overlap[r] for r in range(len(mass)))
        assert all(invariant[r] <= overlap[r] for r in range(len(mass)))
        assert overlap == overlap[::-1] and invariant == invariant[::-1]
        assert overlap[n*m] == degrees[n*m]
        assert not any(invariant[1::2])
        if m <= 5:
            direct = Counter()
            for word in product(letters, repeat=m):
                j = sum(w for _, w in word)
                direct[sum(i for i, _ in word), j % weights_mod if weights_mod else j] += 1
            assert data == direct
        yield m, mass, overlap, invariant


def example():
    alphabet = [(0, 0), (1, 1), (1, 1), (2, 0), (3, -1), (3, -1), (4, 0)]
    v, c, C = [Fraction(sum(f(i-2, w) for i, w in alphabet), 7)
               for f in (lambda j, w: j*j, lambda j, w: j*w, lambda j, w: w*w)]
    gamma2 = 1/(v-c*c/C)-1/v
    assert (v, c, C, gamma2) == (Fraction(12, 7), Fraction(-4, 7), Fraction(4, 7), Fraction(7, 24))
    print("Circle example. Exact gamma^2 =", gamma2)
    print(" m    k     exact rank / size (rounded)   Gaussian comparison    sqrt(m)*loss at k=1")
    cases = 0
    for m, degrees, ranks, inv in power(alphabet, 96):
        cases += len(ranks)
        assert all(v > 0 for v in inv[::2])
        if m in (4, 16, 36, 64, 96):
            for k in (1, round(sqrt(m)), round(2*sqrt(m))):
                r = 2*m-k
                ratio = Fraction(ranks[r], degrees[r])
                print(f"{m:2}  {k:3}        {float(ratio):.9f}                 {erfc(k*sqrt(gamma2/(2*m))):.9f}",
                      f"             {sqrt(m)*(1-ratio):.9f}" if k == 1 else "")
    print("Limit at k=1 (theorem):", round(sqrt(2*gamma2/pi), 9))
    print("Checked", cases, "graded dimensions including both endpoints.")
    cyclic = [(0, 0), (2, 0), (2, 1), (4, 0), (4, -1), (6, 0)]
    for m, degrees, ranks, inv in power(cyclic, 45, 3):
        if m == 1:
            assert degrees[2] == 2 and ranks[2] == 1
        assert all(v > 0 for v in inv[::2])
    print("Disconnected example. Checked all degrees through the 45th power.")
    print("R(1,2)=1, total central overlap=2. Direct word counts agree through m=5.")


if __name__ == "__main__":
    example()

