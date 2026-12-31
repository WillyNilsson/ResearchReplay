# Lifting Hodge tensors of 1-motives and degenerations of abelian varieties

**Willy Nilsson** · Research draft with substantial AI assistance · 31 December 2026

[Read the paper](radical-analytic.pdf) · [LaTeX entry point](radical-analytic.tex) · [Finite checks](check_rank.py)

These are proposed proofs with rational coefficients. They need external review. No priority claim or formal verification. The ordinary Hodge conjecture on smooth abelian varieties remains open.

## What the paper claims

* **Theorems 1, 2 and 9.** Liftability for tensors made from Deligne 1-motives reduces to ordinary algebraicity in a single weight quotient. In particular the strong Beilinson–Hodge question on the product of a semiabelian variety, smooth curves and a smooth projective variety has exactly the ordinary Hodge test on the corresponding completed product with abelian quotient. The Tate version specifies the field and the finite extensions. Section 1 gives a counterexample to the invariant description in Theorems 2.4 and 2.7 of Arapura–Kumar [arXiv:0909.2670v2](https://arxiv.org/abs/0909.2670v2). The objection concerns that proof for lower weights. The top-weight theorem is unaffected.
* **Theorems 10 and 15.** For projective degenerations with smooth total space and suitable generation by abelian varieties on a general fiber, actual mixed Hodge classes on the singular fiber lift to motivic cohomology under conditions on its resolved components. In codimension two the test is precisely algebraicity on those resolutions.
* **Theorems 18 and 21.** Present an abelian variety as the analytic quotient of a semiabelian variety by a lattice acting by algebraic translations. We compute the image of the motivic cycle map on this diagram. For a prescribed family of classes on powers, the possible torus ranks passing the weight test are subset sums of explicit multiplicities. At maximum rank the remaining abelian variety has a Hodge group with no nontrivial rational split torus.
* **Theorem 23 and Proposition 27.** For every positive compatible rank we construct an algebraic family through the given abelian variety up to isogeny, with exactly the original Hodge filtration as limiting filtration. A class has a lift on the action diagram if and only if it has a motivic lift on the singular fiber with the desired specialization. Split Weil classes pass both tests, as does the internal Kuga–Satake projector after adding at most one negative line.
* **Theorem 26.** With the [four-factor tensor theorem](../four-factors/) the rational Hodge conjecture for all abelian varieties reduces to two questions. One concerns codimension two for abelian varieties with anisotropic Hodge group over the rationals. The other concerns algebraicity on the marked smooth fiber for the two specified kinds of classes that pass the singular test.

## Where the smooth problem remains

A class in the homotopy fixed points of algebraic K-theory can encode compatible higher data without giving a coherent complex with an actual lattice action. Likewise, a class on a singular fiber with a prescribed specialization need not come with a cycle deforming to a smooth fiber. Neither implication is assumed in the proposed proofs of the lifting statements. The application concerns an internal projector on abelian varieties. It gives no cycle relating a K3 surface to its Kuga–Satake variety.

## Checking the arguments

Use `latexmk -pdf radical-analytic.tex` and `python3 check_rank.py` from this directory. The script uses the Python 3 standard library with assertions enabled. It checks an alternating tensor, signed projections and residual ranks for 22,140 choices, and Clifford signs and cocharacters in dimensions 3 to 12. It does not check the motivic constructions or the geometric proofs.

The highest-value checks are the enhanced tensor functors in Sections 2–3, the monodromy-equivariant lift in Section 7, the identification of the lattice filtration in Section 8, and preservation of the full limiting filtration by algebraic curve jets in Section 10.
