"""Finite checks for the orientation formulas of partial-computation.tex.

These check integer signs, not the topological or algebraic theorems.
We count inversions and use one-based directions.
"""
from itertools import combinations


def sign(permutation):
    size = len(permutation)
    return (-1) ** sum(
        permutation[a] > permutation[b]
        for b in range(size)
        for a in range(b)
    )


def test_directions(r):
    directions = tuple(range(1, r + 1))
    terms = 0
    for i in range(r + 1):
        for chosen in combinations(directions, i):
            complement = tuple(j for j in directions if j not in chosen)
            eps = sign(chosen + complement)
            # Shuffle the z symbols to their slots amongst the t symbols.
            symbols = list(chosen + complement)
            reorder = 1
            for j in directions:
                idx = symbols.index(j)
                reorder *= (-1) ** idx
                symbols.pop(idx)
            index = eps * reorder * (-1) ** (r - i)
            physical = (-1) ** i
            assert index == (-1) ** r * physical

            for j in complement:
                other = tuple(sorted(chosen + (j,)))
                remaining = tuple(k for k in complement if k != j)
                eps_other = sign(other + remaining)
                assert eps_other == (-1) ** (j - i - 1) * eps
                # Koszul coefficient of the face in direction j.
                t = complement.index(j)
                s = other.index(j)
                for k in (0, 1):
                    # Tensor differential plus b_j - 1 = -b_j (b_j^-1 - 1).
                    tensor = eps * (-1) ** (k + i + t + 1)
                    # Hom differential d(f) = d f - (-1)^k f d.
                    internal_hom = eps_other * (-1) ** (k + s + 1)
                    assert tensor == internal_hom
                    terms += 1
    return 2**r, terms


if __name__ == "__main__":
    counts = [test_directions(r) for r in range(13)]
    print(f"Ranks 0 through 12, {sum(c[0] for c in counts)} subsets")
    print(f"All {sum(c[1] for c in counts)} differential signs agree")
    print("All shuffle and physical-orientation signs agree")
