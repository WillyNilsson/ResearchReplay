# Betti K-theory from discrete operator coefficients

**Willy Nilsson** · Research draft with substantial AI assistance · 31 December 2026

[Paper](schatten.pdf) · [LaTeX source](schatten.tex)

The proposed comparison applies to every separated scheme of finite type over the complex numbers. Take nonconnective algebraic K-theory with coefficients in the union of the finite Schatten classes, or in the compact operators. In both cases the result is periodic topological K-cohomology of the analytic space, integrally. For an affine variety the input uses the ordinary algebraic tensor product of its coordinate ring with the operator ideal.

For example, the draft computes the groups for the product of two punctured elliptic curves and for the projective linear group of degree two. The latter illustrates the torsion in the comparison. The same computation works in homotopy K-theory for any intermediate ideal between a Schatten class and the union. Ordinary K-theory for an individual Schatten ideal can behave differently.

The proof combines work of Cortiñas and Thom with analytic descent inspired by [Hexagon 2612.11875](https://hexagonmath.org/abs/2612.11875v1), followed by an induction using excision and resolution. It does not assume the operator comparison theorems in that manuscript. The deduction about a single weak Schatten ideal in Corollary 18 uses [a companion draft](../positive/). The main comparison is independent of that deduction.

The proof has had a separate AI audit and needs expert review. It does not remove infinite-dimensional coefficients or establish the ordinary Hodge conjecture. No priority claim.

Build with `latexmk -pdf schatten.tex`. Run `python3 checks.py` for exact finite polynomial versions of the two kernel factorizations and the cellular arithmetic of the examples. These checks do not verify descent or the spectral comparison.
