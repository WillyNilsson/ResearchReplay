# Gaussian matrix lifts of Hodge classes in arbitrary torus rank

**Willy Nilsson** · Research draft with substantial AI assistance · 31 December 2026

[Paper](cover.pdf) · [LaTeX source](cover.tex) · [Sign checks](check_partial.py)

A period presentation with a torus of rank r associates an abelian variety of smaller dimension to the original one. We propose a transfer from the algebraic K-theory of the action diagram to algebraic K-theory on the smooth abelian variety with Gaussian matrix coefficients indexed by the r-dimensional lattice. The topological Chern character is the class on the diagram, up to a common orientation sign.

## Results and dependencies

- Sections 1–8 compare the topological index with the Betti realization, then construct the analytic transfer over a polarized presentation. The proof uses the matrix and excision arguments of the [rapid matrix paper](../rapid-matrices/).
- Theorem 8 gives Gaussian bounds in this construction.
- Theorem 9 and Corollary 10 use the [lifting paper](../lifting/) to pass in both directions between rapid matrix realization of a compatible class and realization of its residual classes. This includes individual cohomology components with arbitrary smooth projective factors.
- Using the [four-factor reduction](../four-factors/) as well, the rapid matrix version for all complex abelian varieties reduces to codimension two on those with anisotropic Hodge group over the rationals.
- For any fixed CM field, a first counterexample to algebraicity of split Weil classes would have a lift with Gaussian matrices in lattice dimension equal to the degree of the field. For imaginary quadratic fields this gives an exponential bound after reindexing by a single integer.

The ordinary Hodge conjecture requires removing the coefficients. This draft does not settle it. No priority claim. An independent AI check examined the Gaussian reduction, the diagonal comparison and the proof with residual classes. Outside review is needed.

## Reproduction

Run `latexmk -pdf cover.tex` and `python3 check_partial.py` in this directory. The script exhausts the differential signs and subset shuffles through rank twelve. It does not certify geometric, analytical or K-theoretic arguments.
