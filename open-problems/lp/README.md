# No coarse embedding from Lₚ to ℓₚ for p > 2

**Research draft for independent review. We make no claim of priority.** Literature searches are incomplete. Prepared for Willy Nilsson with substantial AI assistance.

[Read the paper](lebesgue.pdf) · [LaTeX source](lebesgue.tex) · [Lean declarations](lean/LpO/Problem24.lean) · [Replay](lean/replay.txt) · [Axioms](lean/axioms.txt)

[Baudier and Lancien, Problem 24, p. 222](https://arxiv.org/abs/2512.00817v1) concerns ordinary coarse embeddings from functions on the unit interval to sequences. A map is coarse in the sense used here if bounded input distances uniformly give bounded output distances and output distances tend uniformly to infinity when input distances do. The proposed answer is negative for every finite p > 2. Arbitrarily slow growth at infinity is allowed.

## Comparison with Jim Broadbent's preprint

[Jim Broadbent, *Coarse nonembeddability of Lₚ into ℓₚ for p > 2*, v1](https://hexagonmath.org/abs/2612.09355v1) also answers Problem 24. His Theorem 1 bounds the least image distance at each radius by **twice** the limiting oscillation at zero for bornologous maps from ℓₚ(ℓᵣ) to ℓₚ, for 1 ≤ r < p and p > 2. Corollary 2 covers the unit interval. The preprint also discusses the complex nonembedding. These conclusions overlap directly.

For comparison, our written theorem uses **one** times the oscillation, with a matching example. It also permits a different target exponent q in the stated range. Our Lean proof obtains the coefficient two for the interval case and proves a mixed-exponent obstruction. The sharp coefficient needs separate review. This comparison was added to the guide on 27 December 2026 after the paper was archived. We make no inference about priority.

## Formal scope

- [LpO.problem24](lean/LpO/Problem24.lean) proves this negative answer from the usual real Lebesgue space on the unit interval to the real sequence space. The [definition of Coarse](lean/LpO/Basic.lean) includes both quantifiers above.
- The same file proves the mixed-exponent obstruction for 2 ≤ q < ∞ and 4 − 4/q < p < ∞, and collapse on every sphere for uniformly continuous maps. [Interval.lean](lean/LpO/Interval.lean) constructs the test configurations inside the interval space.
- The Lean proof of [interval_sphere](lean/LpO/Problem24.lean) obtains 2C + ε for a local oscillation bound C and arbitrary ε > 0. This suffices for Problem 24. The sharp coefficient one, complex scalars, other row exponents and the direct-sum consequence are written arguments in the paper.

## Earlier work and related questions

[Baudier, §2.5.2](https://arxiv.org/abs/1210.0588v3) discusses the problem. [Kalton and Randrianarivony](https://doi.org/10.1007/s00208-007-0190-3) treated maps with linear control at infinity. [Święcicki](https://arxiv.org/abs/2012.00097v1) treated equivariant maps. [Siyuan Li](https://hexagonmath.org/abs/2612.04560v1) supplied the influential directional averaging and scalar power estimates. The [companion growth paper](../growth/) considers two independent growth restrictions and a different target.

## Reproduction

Use Lean 4.28.0 via elan, Python 3 and the pinned mathlib revision. From this folder, run

    cd lean
    lake exe cache get
    lake build
    lake env python3 verify.py

The last step builds the local modules in a temporary directory, checks the declarations in [LpO.lean](lean/LpO.lean) and replays the proofs. The recorded dependencies are propositional extensionality, classical choice and the quotient soundness axiom. Compile the paper with three passes of pdfLaTeX.
