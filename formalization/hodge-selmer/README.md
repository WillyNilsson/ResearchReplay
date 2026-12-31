# Lean proofs for Hodge and Selmer research

This AI-assisted formalization for independent review uses the [ResearchReplay snapshot at 2da74a88](https://github.com/WillyNilsson/ResearchReplay/tree/2da74a88ff8fc46bc67cbf6aa111aa5d31206035). It contains **54 proof modules** under [Nilsson/](Nilsson/), the aggregate import [Nilsson.lean](Nilsson.lean), a [138-declaration audit](Audit.lean), the pinned Lake project, verification script, proof notes and logs. All line references are to the pinned snapshot. No manuscript file or other formalization is imported by Lean.

Run the following from the repository root with the pinned Lean release available.

```bash
cd formalization/hodge-selmer
lake exe cache get
lake build
lake env lean Audit.lean
```

For the independent replay and filtered cache instructions see [BUILD.md](BUILD.md).

## Main results

**Conditional rank for the new twists argument.** Write K = ker p and C = T(K). For every perturbation U, projection gives a linear equivalence from ker(T + U ∘ p) to the kernel on V/K → W/C provided T is injective on K. The affine map on the space of perturbations is surjective, with constant fiber cardinality even without that injectivity. The two quotients remove equal dimensions under injectivity. Over a finite field of order Q, put m = dim(V/K), n = dim(W/C), r = min(m,n) and s = max(m,n). The number of maximal-rank perturbations is

    Q^(dim A · dim W − mn) · ∏_{0 ≤ j < r} (Q^s − Q^j).

The failure probability is at most Q^(−|dim V − dim W|), in particular the requested binary bound. The proof also gives the sharp support criterion for every deletion of up to d columns, and counts lifts with prescribed values on the removed coordinates. [Twists.md](Twists.md) states the further conditional infinitude argument.

**Selmer Lemma 13.** For any fixed tuple sizes, rank bound r and ε > 0, the dimension threshold in `Nilsson.Obstruction.ramsey` works uniformly for every family of binary spaces and symmetric bilinear b with b(A,A)=A. Under the uniform law on products of ordered independent tuples, the chance that **some** nonempty upper-entry combination has rank ≤ r on the varying control space is < ε. The proof includes all combinatorial and sampling steps. [Ramsey.md](Ramsey.md) explains the finite pigeonhole argument and the exact definitions.

**Selmer prescription.** `Nilsson.Weighted.joint_controls` combines that lemma, weighted division, all-digit prescription and the whole-group argument. Given the tensor theorem and ordered plans it first chooses a size threshold, then selects the tuples for any admissible b. For a compatible arithmetic model on those tuples, one bit assignment gives all prescribed abstract group isomorphisms and injective quotient maps. The hypothesis on the selected half-entries is the mixed-difference formula on permitted directions. The high ranks and the existence of the bit assignment are conclusions.

**Hodge signs and real character.** The proof of the cyclic obstruction uses the Chern action, cancellation on an arbitrary number of factors, a rational perturbation, and a projective-bundle argument. The resulting sign identifies the radical on rational primitive cycles of positive codimension using all complementary cycles. The other application constructs joint tests, proves properness and the bounds from geometric data, and obtains one real character on the generated algebra. The geometric inputs are explicit structures.

## Statement and source index

Names below are relative to `Nilsson`. Each proof note gives hypotheses, scope and remaining steps. [logs/statements.log](logs/statements.log) gives the checked Lean signatures and axiom reports, including the actual implicit arguments. Structure fields are defined in the linked modules.

| Source target | Main declaration and source | Coverage and proof notes |
|---|---|---|
| Conditional twists argument | [Quotient.lean](Nilsson/Quotient.lean) · `kernelEquiv`, `induced_fiber_card`, `rank_formula` | [Twists](Twists.md) gives the arbitrary-field reduction, uniform fibers and the rank law. |
| Finite rank and deterministic deletion | [Twists.lean](Nilsson/Twists.lean) · `binary_conditional_rank_bound` · [Distribution.lean](Nilsson/Distribution.lean) · `conditional_rank_exact`, `conditional_failure_probability` · [Deletion.lean](Nilsson/Deletion.lean) · `all_deletions_iff`, `count_with_prescribed` | [Counts](Count.md) and [deletion](Deletion.md) include all dimensions, the nonzero-vector and dual counts and forced-coordinate lifting. |
| Infinitely many labels | [Sampling.lean](Nilsson/Sampling.lean) · `Sampling.Batch.infinitely_many` | [Twists](Twists.md) requires growing gaps, vanishing aggregate distributional loss, escape of labels, and transfer from successful samples. |
| `selmer.tex` §5, `lem:graphs` | [Exterior.lean](Nilsson/Exterior.lean) · `Graph.graph_bound` | [Links](Links.md) and [coordinates](GraphCoordinates.md) prove the estimate on sums of exterior squares for Δ detecting independent vertical pairs. |
| §7.2, Lemma 13, `lem:ramsey` and `eq:matrixobstruction` | [Ramsey.lean](Nilsson/Ramsey.lean) · `Obstruction.ramsey`, `Obstruction.exists_good` | [Ramsey](Ramsey.md), [boxes](Box.md), [blocks](Links.md) give the full uniform assertion and simultaneous existence. |
| §8.1, Lemma 15, `lem:digits` | [AllDigits.lean](Nilsson/AllDigits.lean) · `Digits.digits_polynomial` | [Digits](Digits.md) and [degree](Degree.md) include finite Fourier estimates, mixed differences, tensors and the polar-rank argument conditional on the independent Janzer–Milićević theorem `Digits.TensorInverse`. |
| §8.2, unnumbered column test, radical and lifting | [Selmer.lean](Nilsson/Selmer.lean) · `Selmer.Data.column_test`, `Selmer.Data.entire_group`, `Selmer.Data.sha_double` | [Selmer](Selmer.md) gives the abstract cochain and duality assumptions, all levels and the 2-divisible-kernel deduction. |
| §8.2, Theorem 14, `thm:allsha`, sufficiency with q ≥ 2 | [Realization.lean](Nilsson/Realization.lean) · `Weighted.joint_controls` · [Weighted.lean](Nilsson/Weighted.lean) · `Weighted.Family.schur` | [Weighted](Weighted.md) gives the exact scale factors, inversion, mixed differences, prescribed elementary entries and conditional group realization. |
| `signs.tex`, `forbidden`, `rational`, `wedge`, part of `main` | [Forbidden.lean](Nilsson/Forbidden.lean) · `Cyclic.forbidden` · [Geometric.lean](Nilsson/Geometric.lean) · `Hodge.ProjectiveData.sign_and_radical_from_bundles` | [Cyclic obstruction](Forbidden.md) and [Hodge](Hodge.md) specify the bundle constructions, Lefschetz maps, traces and product inputs. |
| `real.tex`, `joint`, `proper`, `bounds`, `choice` | [JointTests.lean](Nilsson/JointTests.lean) · `Tests.joint`, `Tests.character` | [Character](Character.md) covers the test system, scalar extension, auxiliary geometry, graph and transpose data and the real homomorphism. |
| `fields.tex`, `fairbits`, `eq:basechars`, `basechange` | [FairBits.lean](Nilsson/FairBits.lean) · `weighted_fair_bits` · [BaseChange.lean](Nilsson/BaseChange.lean) · `basechange_limits` | [Fair bits](FairBits.md) gives exact finite sign counts and the conditional deduction of G+6, G+2 and 4 from moment and lower-bound hypotheses. |

## Application boundaries

* The new twists problem still needs the actual arithmetic reduction, the model for the inert coordinates modulo the all-ones vector, estimates on the joint perturbation law and exceptional mass, growth of the dimension gap and escape and transfer of twist labels. Coordinate marginals alone are insufficient.
* The Selmer application still needs the tensor inverse theorem for the digit step, and arithmetic constructions of the spaces, switches, pairings, eliminated cochains and fixed test functional. In particular it needs the Hessian identity on earlier test rows too. Constructing the arithmetic quotient, proving rank zero for the curve, the necessity argument and counting positive proportions remain external.
* The geometric applications require the stated cohomology and cycle structures, actual ample bundles and covers, Künneth data, projective bundle relations and hard Lefschetz. The graph and transpose identities for the bounds are further inputs. The project does not build Weil cohomology, complete the codimension-zero argument or pass to the real numerical quotient.
* The base-change limits require the arithmetic duality, local translation, moment and sieve inputs listed in [FairBits.md](FairBits.md). There is no separate proof here of the second-moment or Goldfeld manuscripts.

## Reproduction and provenance

See [BUILD.md](BUILD.md) for exact commands, versions and replay details. The project is self-contained apart from the standard Lean and Mathlib dependencies. The logs record a local verification run. All conditional statements require the inputs detailed in the proof notes.
