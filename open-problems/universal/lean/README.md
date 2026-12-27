# A sharp coarse embedding of c₀ into a space with separable bidual

Baudier and Lancien ask in Chapter 11, Problem 27, p. 256 of [arXiv 2512.00817v1](https://arxiv.org/abs/2512.00817v1) whether a Banach space with separable bidual can contain a coarse copy of c₀. The answer proved here is yes. This directory supplies the Lean proofs accompanying paths.pdf.

## Main statements

In Bidual/Optimal.lean, Bidual.exact_problem27 constructs a real Banach space Y with norm-separable continuous bidual, and one uniform and coarse embedding f of real c₀ into Y satisfying

    d/3 ≤ dist(f(x), f(y)) ≤ max(d, sqrt(d))   for d = dist(x,y).

Bidual.optimality proves that for every map into a real normed space with norm-separable bidual, the estimates

    a d - C ≤ dist(f(x), f(y)) ≤ b d + C     with b ≥ 0

imply 3a ≤ b. Since max(d, sqrt(d)) ≤ d + 1/4, these statements together give the optimal coarse Lipschitz distortion 3. No continuity is required in the lower-bound theorem.

* The source is mathlib's ZeroAtInftyContinuousMap ℕ ℝ with the supremum distance. StrongDual ℝ denotes the continuous dual with its usual norm in this setting.
* Bidual.Coarse in Main.lean states the two metric control conditions. IsUniformEmbedding comes from mathlib.
* Bidual.bidual_separable in Separable.lean proves norm separability for the underlying array space. Bidual.Exact.sep in Graph.lean transfers it to the final equivalent graph norm.
* Bidual.Obstruction.weighted in Sharp.lean proves the two-scale obstruction for all real r ≥ s ≥ 0. In particular a snowflake isometry requires 6^α ≤ 2.
* The simpler Bidual.problem27 in Main.lean uses a single resolution, has an additive error on general inputs and has a sharp estimate on integer coordinates. The final theorem exact_problem27 removes the additive loss in the lower bound for all inputs.

The proof is independent of the longer paper on universality. It covers the stated c₀ results. The all-spaces construction, the higher dual hierarchy and the positive direction of the snowflake isometry theorem are separate arguments in prose.

## Verification

Use Lean 4.28.0 and the mathlib revision pinned in lakefile.toml. With elan, Lake, Git, Python 3 and network access, run the following in this directory.

    lake update
    lake exe cache get Mathlib.Analysis.LocallyConvex.Separation Mathlib.Analysis.Normed.Module.Dual Mathlib.Analysis.Normed.Module.WeakDual Mathlib.Data.Nat.Pairing Mathlib.Tactic.FieldSimp Mathlib.Tactic.GCongr Mathlib.Tactic.Linarith Mathlib.Tactic.Positivity Mathlib.Tactic.Ring Mathlib.Topology.ContinuousMap.Bounded.Normed Mathlib.Topology.ContinuousMap.ZeroAtInfty Mathlib.Topology.Instances.Nat Mathlib.Topology.Ultrafilter
    lake env python3 verify.py

The checker compiles all local modules into an empty temporary directory with warnings as errors, checks the axiom reports, and runs leanchecker on the entire local dependency graph. replay.txt is the recorded successful run against a prepared mathlib cache. The three standard dependencies reported by Lean are propext, Classical.choice and Quot.sound. No precompiled local proof or custom axiom is supplied.

## Provenance

Research draft and Lean code generated with AI assistance for Willy Nilsson, December 2026. A formal proof certifies the precise statement checked. Identification of the published question, novelty and exposition require independent review.
