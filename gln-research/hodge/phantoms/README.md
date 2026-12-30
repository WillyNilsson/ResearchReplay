# A nonuniversal phantom and infinite Grothendieck groups

Willy Nilsson · Research draft with substantial AI assistance · 30 December 2026

[Paper](phantoms.pdf) · [LaTeX source](phantoms.tex) · [Checks](check_phantoms.py)

## Proposed answers

[Sosna, Section 5](https://arxiv.org/abs/1511.07711v2) asks whether a phantom can fail to be universal, and whether vanishing Hochschild homology forces a finite or at least torsion Grothendieck group.

- **Question 5.** The proposed example is an admissible category on a simply connected complex threefold. Its Grothendieck group and Hochschild homology are zero. Taking the product with one curve gives a nonzero class of order five, detected explicitly by the diagonal. The class remains nonzero over the function field of the curve. Over every algebraically closed extension the original Grothendieck group remains zero.
- **Question 1, finiteness.** For a deformation, taking the product with a Kummer K3 surface gives a category with zero Hochschild homology whose Grothendieck group is a countably infinite direct sum of copies of $\mathbb Z/5$. This leaves the general torsion question open.

The integral $K$-motive of the phantom has order five. Its positive algebraic $K$-groups are all $(\mathbb Z/5)^{2g}$, for any prescribed $g\ge1$. The construction also gives an embedding on a smooth rational fivefold. With the lower bounds of [Matsumoto, Corollary 1.2](https://hexagonmath.org/abs/2612.01244v1), these ambient dimensions are sharp for nonuniversal phantoms.

## Hypotheses and checks

The explicit genus-one example uses the Fermat quintic and $y^2+y=x^3+2x$. The infinite group uses independent transcendental parameters and [Diaz, Theorem 1.1](https://arxiv.org/abs/1806.09195v2). The paper makes no number-field assertion for that conclusion. Sections 2–5 modify the [Godeaux collection](https://arxiv.org/abs/1206.1830v2) and apply [cyclic quotient results](https://arxiv.org/abs/1701.01331v2). Section 6 proves failure of universality. Sections 7–8 prove the integral and higher group assertions. Sections 9–10 treat the infinite group.

Run `python3 check_phantoms.py` with Python 3. It uses the intersection table of Böhning, Graf von Bothmer and Sosna to check the exceptional sequence numerically, the reversal and the changed torsion twist. It also checks the elliptic calculations, invariant monomials, rank identities for 100 genera, and 156,875 component intersection calculations. It does not verify sheaf cohomology, the semiorthogonal decompositions, the motivic argument or the general proofs. Rebuild with `latexmk -pdf phantoms.tex`.

This draft has not received external peer review. The literature search is incomplete and no priority is claimed.
