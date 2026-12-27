# Stable metrics at arbitrary density and weak compactness

[Manuscript](stable.pdf) · [LaTeX](stable.tex) · [Lean sources](lean/) · [Kernel replay](lean/replay.txt) · [Sources and overlap](literature.md)

**Research draft for review. We make no claim of priority.** Literature checks are incomplete. This project was initiated by Willy Nilsson, with the arguments, code and drafts developed using AI. Kernel checking and peer review answer different questions.

## What this addresses

N. J. Kalton asked in [Problems 6.1 and 6.2](https://doi.org/10.1093/qmath/ham018) about coarse and uniform embeddings of reflexive spaces into stable metric spaces. The unrestricted simultaneous question is explicit in [Baudier, Schlumprecht and Zsák, Problem A](https://arxiv.org/abs/2309.11391v1).

The [ProofAtlas entry ranked 418 on 27 December 2026](https://www.proofatlas.ai/open-problems/#problem-coarse-embedding-separable-reflexive-banach-spaces-stable-metric-spaces) is the separable coarse case. [Wentao Li, Theorem A](https://hexagonmath.org/abs/2612.09246v1) reports the separable theorem, the optimal factor three and Lean proofs. His Corollary 5.2 also gives the sharp general cut constant. We do not present those conclusions as first results.

## What is proved here

For every reflexive Banach space, of arbitrary density, there is **one stable metric on its entire underlying set** between one third of the original distance and the original distance. The identity map is both a coarse and a uniform embedding. The construction uses finite-dimensional projections and scalar distance tests. No basis or approximation property is assumed. The proof of the arbitrary-density theorem is independent of the separable construction and of Li's proof.

Section 6 extends the result to subsets of any Banach space whose bounded subsets are relatively weakly compact. It characterizes bi-Lipschitz embeddability into stable spaces and gives exact localization. A countable stable metric space forces the unit vector basis of ℓ₁ in every isometric Banach realization. This illustrates a failure of attainment in the characterization.

## Formal verification

The project uses Lean 4.28.0 and pins mathlib in [lakefile.toml](lean/lakefile.toml). The Lean statements are over the real field. A complex reflexive space may be viewed as real without changing distances.

| Lean declaration | Scope |
|---|---|
| [Kalton.stable_metrization_all](lean/Kalton/Arbitrary.lean) | A new metric on the whole space at any density, both stability formulations and the sharp bounds |
| [Kalton.problem_6_1 and problem_6_2](lean/Kalton/Questions.lean) | A single coarse and uniform embedding and the uniform embedding of the closed unit ball |
| [Kalton.bands_exist](lean/Kalton/Density.lean) | Construction of the block system from reflexivity |
| [Kalton.stable_metrization](lean/Kalton/Main.lean) | Independent proof for separable spaces, together with the stability definitions |
| [Kalton.sharp_distortion](lean/Kalton/Sharp.lean) | A fixed separable reflexive example forcing distortion at least three, with attainment |
| [Kalton.coarse_sharp](lean/Kalton/Questions.lean) | The same lower bound allowing additive errors |
| [Kalton.optimal_controls_all](lean/Kalton/AllControl.lean) | Exact criterion for the universal lower and upper controls |

Section 6, the two cut estimates and bibliographical conclusions are prose arguments. The Lean project does not cover them. Reflexivity in Lean means surjectivity of the canonical map into the continuous bidual. Stability is stated in terms of iterated limits of distances, both ordinary and along ultrafilters.

## Reproduce

From the lean directory with elan, git, Python 3 and a network connection, run

    lake update
    lake exe cache get Mathlib.Analysis.InnerProductSpace.Dual Mathlib.Analysis.InnerProductSpace.l2Space Mathlib.Analysis.LocallyConvex.Separation Mathlib.Analysis.Normed.Module.Dual Mathlib.Analysis.Normed.Module.WeakDual Mathlib.Tactic.Linarith Mathlib.Tactic.NormNum Mathlib.Tactic.Positivity Mathlib.Tactic.Ring Mathlib.Topology.Ultrafilter
    lake env python3 verify.py

The checker recompiles local modules from source with warnings treated as errors, audits the named theorems and replays all local modules using leanchecker. Each audited theorem reports propext, Classical.choice and Quot.sound. See the [declarations and audit list](lean/Kalton.lean). A standard Lake build can also be run with `lake build Kalton`.

For the paper, run `pdflatex -halt-on-error stable.tex` three times with a recent TeX Live installation.
