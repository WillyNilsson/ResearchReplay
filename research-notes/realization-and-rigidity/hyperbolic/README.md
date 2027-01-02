# Tensor prices on hyperbolic spaces and an obstruction to approximation

Research drafts by Willy Nilsson with substantial AI assistance from ChatGPT and Codex. Both arguments are proposed proofs open to independent review.

## Tensor spectral prices on real hyperbolic spaces

[Manuscript (PDF)](Hyperbolic.pdf) · [LaTeX](Hyperbolic.tex) · [Test program](hyperbolic.py) · [Output](hyperbolic.txt)

Theorem 1 proposes compatible tensor spectral prices over every field on every real hyperbolic space and on finite Euclidean products of such spaces. It does not construct an explicit spectral point for a prescribed tensor. Theorem 3 glues a tree of copies of a Hadamard manifold along disjoint fixed sets, under an approximate invariance condition and a hypothesis on powers. The proof modifies OpenAI’s star construction to impose many normal-direction tests at different gluing sets simultaneously.

The geometric step uses two copies of a space with a free isometric action. Gluing successive twisted diagonals creates a new coordinate weighted by the speed of that action. The argument starts with Euclidean spaces and gives iterated metrics agreeing with hyperbolic space near a range of coordinate hyperplanes. By distributing each horizontal coordinate over many dimensions, one can fit an arbitrarily large hyperbolic ball in this range.

The key external inputs are [OpenAI’s calculus of prices](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/prices.tex) and [Section 3.3, cube and permutation arguments](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Riemann-hypothesis-for-elliptic-curves-over-Q-and-their-symmetric-powers-December-19-2026/build/main.tex#L13657-L14405) from the December 19 manuscript. Only the tensor arguments are used from the latter. The paper links the corresponding flat law and submodularity files.

Run `python3 hyperbolic.py` with the standard library. The checks include noncommuting finite foldings, independent letters after count restrictions, 4,096 paired mask calculations in several characteristics, the hinge metric and a rational-coordinate verification of the Fermi embedding. They test finite steps only. The permutation and ordinary-sum estimates in Sections 3–4 and the simultaneous limit in Sections 6–8 deserve particular scrutiny.

## When trees of Euclidean spaces approximate a Hadamard manifold

[Manuscript (PDF)](Hypersurfaces.pdf) · [LaTeX](Hypersurfaces.tex)

Theorem 1 characterizes this approximation when the curvature operator has rank at least two everywhere. A five-point separator forces flat hypersurface patches and the Ricci eigenline determines the resulting foliation. The construction in the other direction is [Theorem 4 of the earlier plane paper](../planes/Planes.pdf).

Every open ball in real hyperbolic space of dimension at least three has a finite obstruction to approximation even by arbitrarily large $\ell_q$ products of such trees, for each fixed $1<q<\infty$. The proof uses [Lytchak, Theorem 1.5](https://arxiv.org/abs/1001.0804v1). Thus the first paper goes beyond approximation by this family of spaces. The second paper also gives a linear inequality test for spectrality under irreducible holonomy. It does not identify a smallest obstructing configuration.
