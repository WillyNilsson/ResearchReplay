# Generalized Hodge for powers of cyclic covers beyond abelian realization

**Willy Nilsson** · Research draft with substantial AI assistance · 31 December 2026

[Read the paper](beyond.pdf) · [LaTeX entry point](beyond.tex) · [Finite checks](check_beyond.py)

Proposed proofs over the complex numbers. No priority claim, external peer review or formal verification.

## Main claims

* **Geometric degree lowering.** For a cyclic cover of the projective line of order 3, 4 or 6 with primitive signature $(p,q)$, $p\ge q+2$ and $q>0$, a CM correction of the $(q+1)$st exterior power has a split geometric realization in degree $q$ of smooth projective $q$-folds. The construction uses a symmetric-power quotient, an elliptic fibration covered by rational curves and a specialization argument. This conclusion holds at every smooth configuration.
* **Obstruction to abelian sources.** At a very general point with $q\ge2$ no nonzero Hodge substructure of this corrected piece can be realized in degree $q$ of any abelian variety. In the first triple-cover example the piece is 40-dimensional and the new sources are surfaces.
* **All powers.** For $p-q=2$ or $3$ the geometric input completes the list of fundamental exterior powers needed to prove the generalized Hodge conjecture on all powers of the Hodge-generic primitive factor. Theorem 2 and Corollary 14 include mixed products. The maps give Chow motive splittings in the predicted dimensions. On powers of a single simple triple-cover Jacobian the excess degree forced by abelian sources can grow without bound.
* **Scope.** The paper uses earlier ideas of Schoen, the OpenAI work on abelian covers, and symmetric-square constructions of rStation authors, among others. The restricted-order proofs are given separately from the optional extension to arbitrary CM companions. The latter uses ordinary Hodge for CM varieties as claimed in a preprint. The full Hodge conjecture, arbitrary signature gaps and arbitrary special fibers in the all-powers statement remain outside this result.

See also the [general abelian realization test](../abelian-level/) and [mixed products](../mixed-products/).

Run `latexmk -pdf -halt-on-error beyond.tex` and `python3 check_beyond.py` from this directory. The script checks 2,097 branching profiles, 652 exterior powers and 2,001 coordinate transformations over a finite field. These tests do not check the geometric or motivic arguments.
