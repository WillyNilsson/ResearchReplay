# Negative algebraic K-theory of operator ideals and sharp decay thresholds on algebraic tori

**Willy Nilsson** · Research draft with substantial AI assistance · 31 December 2026

[Paper](main.pdf) · [LaTeX source](main.tex) · [Exact checks](checks.py)

A finite collection of rapidly decreasing matrices can produce topological classes on an algebraic torus that no finite algebraic family of matrices produces. The decay rate determines exactly when this happens in degrees two and four.

## Results in the draft

- **Theorem 17** considers a two-sided ideal J of bounded operators contained in the compact operators K. In algebraic degrees −2 and −4 the map from J to K is split surjective or zero. The test for surjectivity is membership in J of the diagonal with entries exp(−j) or exp(−√j), respectively. We do not compute the kernel.
- **Theorem 15 and Corollary 16** relate all degrees to exterior coefficients on algebraic tori, periods around normal crossings and evaluation over the rational function field.
- **Corollary 19** gives the minimum lattice dimension for a degree-four generator. Gaussian entries require four dimensions. Entries decreasing faster than every exponential require three.
- **Theorem 21 and Corollary 24** give the exact thresholds for weights 3 and 4 in cohomological degree two and weights 5 through 8 in degree four as the smooth affine variety varies. For weight 2p + k in degree 2p the test is membership of the diagonal with entries exp(−j^(2/k)).
- **Theorem 27** gives bounds in the four highest weights in every even degree at least four. The proof uses a Hermitian–Yang–Mills metric preserving a holomorphic splitting, a curvature estimate linear in the rank and a localization argument with random representatives of fixed cohomology classes.

## Scope

We have no sharp necessity statement for degrees −6 and below in general. The affine examples rule out one approach to removing matrix coefficients from the [Gaussian lifts](../gaussian-lifts/). A smooth projective class restricts to the lowest weight, where these obstructions do not apply. This leaves the ordinary Hodge conjecture open.

The larger decay classes in [Hexagon 2612.11875](https://hexagonmath.org/abs/2612.11875v1) contain all of these diagonal operators. The present arguments are independent of that proposed comparison. No priority claim. Separate AI checks examined the Gaussian estimates, K-theory comparisons, Hermitian metrics and the examples. The draft requires external expert review.

## Reproduction

Run `latexmk -pdf main.tex` and `python3 checks.py` in this directory. The script uses SymPy to verify the Bott–Chern sign for one noncommuting metric jet with primitive curvature, and checks the signs on 114,687 pairs of restriction paths through twelve boundary components. These checks do not certify the proofs.
