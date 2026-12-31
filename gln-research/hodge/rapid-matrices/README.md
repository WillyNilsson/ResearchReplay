# Hodge classes and rapidly decreasing matrices

**Willy Nilsson** · Research draft with substantial AI assistance · 31 December 2026

[Read the paper](holomorphic.pdf) · [LaTeX source](holomorphic.tex) · [Sign checks](check_signs.py)

For a complex abelian variety with a rational splitting of its periods into equal halves, the first totally real, we construct a lift of every rational Hodge class with equal numbers of factors on each side. The lift is in algebraic K-theory with coefficients in a matrix ideal. Its ordinary topological Chern character is exactly the prescribed class. The construction uses group homology, analytic families of line bundles and algebraic Toeplitz boundaries.

The coefficient algebra consists of matrices on a fixed lattice with entries decaying faster than every exponential in the sum of the two lattice norms. Every class obtained with these coefficients on any smooth projective complex variety has Hodge type. We include the trace and integral transform comparisons.

## Scope

- Split Weil classes have such lifts. Using the [four-factor draft](../four-factors/) and the [lifting draft](../lifting/), the image with variable finite lattice dimension is the full rational Hodge space on all powers of a regular Kuga–Satake abelian variety, and on all powers when the derived Hodge and connected Lefschetz groups agree.
- This is a result **with infinite matrix coefficients**. Obtaining ordinary algebraic cycles remains open. There is no assertion of a correspondence from a K3 surface to its Kuga–Satake variety.
- [Hexagon 2612.11875](https://hexagonmath.org/2612.11875) proposes related comparisons for larger decay classes in the context of Clausen's modified Hodge conjecture. Our proof uses a direct construction and does not rely on that preprint.
- No priority claim. The proofs need independent expert review. Separate AI checks examined the group lift, the Stein and operator arguments and the Hodge filtration. They do not constitute peer review.

## Reproduction

Run `latexmk -pdf holomorphic.tex` and `python3 check_signs.py` here. The script exhausts the two finite sign calculations through lattice dimension eight. It cannot certify the geometric or K-theoretic arguments.
