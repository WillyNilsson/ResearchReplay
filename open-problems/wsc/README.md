# Weak sequential completeness and nonlinear embeddings

**Research draft for independent review. We make no claim of priority.** Literature searches are incomplete. Prepared for Willy Nilsson with substantial AI assistance.

[Read the paper](weak.pdf) · [LaTeX](weak.tex) · [Lean](lean/WSC.lean) · [Replay](lean/replay.txt) · [Axioms](lean/axioms.txt)

## Main results

1. [Kalton, Problem 6.4](https://doi.org/10.1093/qmath/ham018). If a Banach space coarsely embeds into a reflexive space, or its unit ball uniformly embeds into one, then every weakly Cauchy sequence has a weak limit. The same necessity holds for stable metric targets. The separation estimates have sharp constants one and two for stable and reflexive targets, respectively.
2. [Kalton, Problem 6.5](https://doi.org/10.1093/qmath/ham018) and [Baudier and Lancien, Problems 33 and 34](https://arxiv.org/abs/2512.00817v1). Property Q is insufficient for the proposed embeddings, even for the dual of an asymptotic c₀ space.
3. Section 5 adds an example where the dual has the Schur property and the predual can have asymptotic c₀ constant arbitrarily close to one. In this example every uniformly continuous map from the unit sphere into a reflexive space sends some pairs at any prescribed distance arbitrarily close together, even at distance two.

## Sources and limitations

Kalton gave earlier obstructions for c₀ and certain quasi-reflexive spaces. The first example for property Q uses [Baudier, Lancien, Motakis and Schlumprecht](https://arxiv.org/abs/1806.00702v3) and [Braga, Lancien, Petitjean and Procházka](https://arxiv.org/abs/1909.12132v2). The explicit separation-ratio constructions extend ideas of [Das](https://arxiv.org/abs/2606.30909v1). The [metric companion](../layers/) answers the overlapping property Q question by a separate argument with optimal constants.

The [stable metric argument](../kalton/) used on separable spans overlaps with [Wentao Li's preprint](https://hexagonmath.org/abs/2612.09246v1). The present proof uses a specific estimate for the iterated limit of two copies of the same sequence. The proof for the needed estimate is included in the Lean package.

## Reproduction

The formalization proves the two implications in Problem 6.4 for real Banach spaces at any density, the stable version, the quantitative upper bounds and the annulus and sphere estimates. See [Main.lean](lean/WSC/Main.lean) and [Annulus.lean](lean/WSC/Annulus.lean). The applications to property Q, examples with prescribed ratios and the Schur dual construction are written proofs. The guide at the end of the paper states the boundary of the formal verification.

With Lean 4.28.0 via elan, Python 3 and the pinned mathlib version, run

    cd lean
    lake exe cache get
    lake build
    lake env python3 verify.py

This rebuilds the local sources, checks theorem dependencies and replays local modules. Compile the manuscript with three passes of pdfLaTeX.
