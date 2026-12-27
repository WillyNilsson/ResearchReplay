# Earlier ProofAtlas studies

**These AI-assisted drafts and explanatory notes were prepared for Willy Nilsson. We make no claim of priority.** Literature searches are incomplete. This page separates the questions that motivated the work from the narrower contributions in these files. None of these four manuscripts has been formally verified.

## Boundary dimensions of Pisot substitution windows

[Paper](pisot.pdf) · [LaTeX](pisot.tex) · [Figure](boundary.pdf) · [Finite checks](../../proofatlas/pisot/)

ProofAtlas rank 293 prompted the study. [Best and Peres](https://hexagonmath.org/abs/2612.00557v1) and [Liu and Liu](https://hexagonmath.org/abs/2612.04443v1) already have proofs of pure discrete spectrum. The draft studies boundary dimensions for arbitrary nonempty unions of substitution windows. For a three-dimensional tent tile it proposes a matching Hausdorff lower bound for the upper estimate of [Scheicher, Sirvent and Surer, Theorem 5.10](https://arxiv.org/abs/2503.16790v3). This step depends on the entropy argument for rotation blocks in Appendix A, which warrants specialist review. The computations confirm finite graph and polynomial data.

## Hierarchical causal models

[Paper](causal.pdf) · [LaTeX](causal.tex) · [Finite checks](../../proofatlas/causal/)

The study grew out of rank 485. [Sun](https://hexagonmath.org/abs/2612.07836v1) gives earlier identification results with deterministic marginal constraints. The focus here is the change from one observed atom to two, including a coanalytic-completeness theorem under the specific model, policy and positivity conditions of the paper. These conditions matter. The rational checks cover examples and identities, leaving the infinite construction and descriptive complexity arguments for written review.

## Exact packing on the sphere

[Technical note](packing.pdf) · [LaTeX](packing.tex)

For rank 473, real quantifier elimination already gives exact computability. The note supplies an explicit selection rule and a bit-complexity argument using a grid encoding for fixed-format compact semialgebraic sets. It computes no previously unknown optimal Tammes configuration. There may be other ways to obtain the same complexity estimate from existing results.

## Arithmetic quantum limits

[Explanatory note](product.pdf) · [LaTeX](product.tex)

This discusses missing hypotheses in the unrestricted wording of rank 96. A product can have all its energy growth on one factor. The phenomenon has [precedent](https://arxiv.org/abs/2202.04379). This leaves the intended question for irreducible lattices untouched.

## Reproduction

Run pdfLaTeX three times for each manuscript in this folder, keeping the boundary figure beside the Pisot source. From the repository root, run `python3 proofatlas/replay.py` for the two sets of finite checks. The scripts predate these public manuscript copies. The separate [Borel project](../../proofatlas/borel/) is already archived.
