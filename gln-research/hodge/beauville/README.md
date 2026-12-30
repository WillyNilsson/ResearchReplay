# Infinitely many inequivalent quasiphantoms on the Beauville surface

**Willy Nilsson** · Research draft with substantial AI assistance · 30 December 2026

[Read the paper](beauville.pdf) · [LaTeX](beauville.tex) · [Finite checks](check_beauville.py)

[Kuznetsov, after Corollary 5.6](https://arxiv.org/abs/1211.4693v2), asks whether the two quasiphantoms in [Galkin–Shinder](https://arxiv.org/abs/1210.3339v2) are equivalent. The proposed answer is **no**, even for additive exact equivalences. The proposed invariant counts morphisms near the extreme degree of iterated Serre functors. For the two categories the entropy functions satisfy

$$
h_t(\mathsf S_1)=6t+\log108+O(e^{-t}), \qquad
h_t(\mathsf S_0)=6t+\log81+O(e^{-t}).
$$

The first homology of this surface was corrected to $(\mathbb Z/5)^3$ by earlier authors. See [Shabalin](https://arxiv.org/abs/1311.4048), [Bauer–Catanese–Frapporti](https://arxiv.org/abs/1402.2109v2) and [Lee](https://arxiv.org/abs/1303.0541v2). The paper uses the third coordinate through projective multipliers on the curves. It explains which sector recovers the six lists in the cited version of Galkin–Shinder.

- Every numerical type of length four lifts. The paper counts all normalized ordered lists of four exceptional lines, computes their leading growth and characterizes exactly those whose complements are equivalent to either of the two original examples.
- A family on this one surface indexed by $c\ge2$ has growth $5t+\log(16(c^2-1))+O_c(e^{-t})$ and pairwise inequivalent complements. They have the same integral $K$-motive, finite Grothendieck group and zero Hochschild homology.
- For distinct multipliers a four by four matrix gives the entropy at every real parameter. In particular $h_0=2\log c+\log64+O(1/c)$.
- Products with one fixed surface from Lee give universal phantoms with unbounded Serre entropy by [Gorchinskiy–Orlov](https://arxiv.org/abs/1209.6183v3). [Ma–Xiong–Yang](https://arxiv.org/abs/2608.11796v1) already have infinitely many inequivalent universal phantoms on a fixed rational surface.

## Reproduction and limits

Run `latexmk -pdf -halt-on-error beauville.tex` and `python3 check_beauville.py` with Python 3.10 or later and assertions enabled. No third-party Python packages are needed.

The script computes curve character multiplicities, counts lifts by two methods and checks the extreme path bounds and spectra. It compares all paths ending at the last evaluation in three copies to a matrix recurrence for $0\le c\le12$ with distinct multipliers. The proofs of eventual stability, of survival in the evaluation filtration and of the passage to entropy are mathematical arguments. The calculations do not verify those arguments. Matching leading invariants alone are not a general test of equivalence.

The paper uses the mutation filtration of [Lin–Zhang](https://arxiv.org/abs/2612.41236v1) and the standard entropy formula for smooth proper categories. This is a proposed proof for review, without a priority claim.
