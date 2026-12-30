# Polarized Weil cohomology with values in real isocrystals

**Willy Nilsson** · Research draft with substantial AI assistance · 30 December 2026

[Manuscript](real.pdf) · [LaTeX source](real.tex) · [Finite checks](check_real.py)

Peter Scholze [asked in 2021](https://mathoverflow.net/a/388940) whether smooth projective varieties over the algebraic closure of a finite field have a Weil cohomology with a compatible real structure in even degrees and a quaternionic one in odd degrees. The compatibility includes products and all cycle classes at once. A supersingular elliptic curve illustrates why one needs the quaternionic structure.

## Proposed results

- **Theorem 1** gives a construction for every algebraically closed field of positive characteristic. It has the usual Betti numbers, mixed hard Lefschetz and positive primitive Hermitian forms for real ample polarizations. The Hodge standard signs hold strictly on primitive algebraic classes modulo homological equivalence in the resulting theory.
- **Corollary 13** transfers a constraint back to ordinary étale cohomology. For an arbitrary rational degree-zero algebraic endocorrespondence in odd degree, every real root of its characteristic polynomial has even multiplicity.
- **Corollary 15** gives a real fiber functor on the even weights of rational numerical motives over the algebraic closure of a finite field. This uses a tensor section.
- **Theorem 16 and Corollary 17** bound effective cycle classes by degree and effective correspondence operators by the adjacent multidegrees in the new realization.

The construction starts with the [cyclic argument for the Hodge sign](../hodge-signs/). It gives a real character on a ring of primitive eigenvalues. Determinant tensors clear every inverse Lefschetz operator while keeping a positive rational normalization. The orthogonal and symplectic first fundamental theorems and a compact group average then yield a simultaneous solution of the real tensor equations.

## Scope of the claim

The target is the standalone real-isocrystal conjecture in Scholze’s answer. [Conjecture 9.5 in his ICM paper](https://arxiv.org/abs/1712.03708) also asks for a global Kottwitz realization and specified local comparisons. Those remain open in this argument. Preserving characteristic polynomials leaves Jordan blocks undetermined. The draft does not deduce semisimplicity of an existing étale realization, the algebraicity of inverse Lefschetz operators, or equality of numerical and homological equivalence. The [related dynamics paper](../dynamics/) distinguishes estimates for prescribed realizations.

This is a proposed proof. The internal reviews were AI-assisted. The literature search is incomplete, and there is no priority claim, external peer review or formal verification.

## Reproduction

Run `latexmk -pdf real.tex` and `python3 check_real.py` with SymPy installed and assertions enabled. The script checks 322 primitive lifts, 70 projective bundle reductions, 7 exterior tensor computations, 62 compact models and 27,993 sign identities. For the cyclic obstruction run `python3 ../hodge-signs/check_signs.py`. These checks cover finite algebraic calculations only. They do not establish the geometric input, the infinite realization or the theorems.
