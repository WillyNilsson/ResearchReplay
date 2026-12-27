# Exact Borel equidecompositions by null-set compression

**Research manuscripts for review · December 2026**

Willy Nilsson directed this investigation. OpenAI Codex developed the proofs, drafted the papers and ran internal reviews using separate model instances. We have no independent human verification or determination of priority.

**Literature update, 27 December 2026. We make no claim of priority for any result.** The literature searches are incomplete. [Wentao Li, *Borel equidecomposition and the absorption of null sets*](https://hexagonmath.org/abs/2612.09233v1), Theorem 1.1, also covers the Euclidean problem, including the use of one finite list of motions under size and inradius bounds. Section 8 reports an end-to-end Lean verification for the Euclidean results, including the matching theorem. That verification belongs to Li's project. The Lean proof here remains conditional on its two stated inputs. Our PDF versions and formal statements are unchanged.

Li's classification includes five geometric actions. [Akihiro Koide's counterexamples to Gardner's conjecture](https://hexagonmath.org/abs/2612.08984v1) concern compact nowhere dense sets outside the interior hypothesis. The [related research archive](https://github.com/WillyNilsson/ResearchReplay/tree/main/open-problems) tracks further papers and checks.

| Manuscript | Main results | Sources |
|---|---|---|
| [Exact Borel equidecompositions by null-set compression](paper.pdf) | Theorem 1 addresses ProofAtlas 466. Theorems 7 and 9 give sharp motion length and simultaneous choices. Theorems 11, 13 and 16 apply the method to pointwise flows and lifting free actions. | [LaTeX](paper.tex) |
| [Exact Borel equidecompositions over local fields](fields.pdf) | Theorem 1 deals with the full isometry group and specified subgroups. Theorems 2 and 3 cover special linear actions on unit spheres in ambient dimension at least three, and in ambient dimension two in positive characteristic. | [LaTeX](fields.tex) |

For a quick reading start with the first four pages of the first paper. A matching theorem leaves a Borel null set of points. We keep several labelled copies of the exceptional set, compress the number of copies, then fit them into smaller cells in the target. Dilation is a tool for changing scale in the proof. Only rigid motions move the pieces.

The fixed group in §3 has a sharp limitation. A bounded Borel set of unit volume is equidecomposable with the unit cube by this group exactly when finitely many of its images under the group cover a nonempty open set. Removing one countable orbit shows why permitting arbitrary isometries in the covering test would give a false criterion.

### A second use of the method

On the half-open unit cube, prescribe a bounded Borel function of integral zero. Regard positive values as units to send and negative values as units to receive. A fixed finite list of rigid motions gives permitted destinations. Theorem 11 constructs bounded nonnegative Borel flows with exactly that net outflow at **every** point, including points invisible to integration. Integer demands can be met by integer flows.

For absolute demand at most one, Theorem 13 bounds incoming and outgoing traffic separately by 1 + ε for real flows. Measured in the specific rational generators in §3, the least word radius of a list working for all such demands grows as Θ(log(1/ε)). The lower bound places a countable orbit entirely on the sending side. Taking the supremum of incoming traffic on that orbit forces at least 1 + ⌈1/ε⌉ available motions. The upper bound shares one auxiliary sheet among many copies of the demand. The cardinality and word radius of a list are distinct.

The local-field paper shows a different application. The finite residue quotients let us construct the compressor directly by finite Hall matchings. The proof credits earlier affirmative arguments for Orzechowski’s expansion questions. We claim no priority for those answers. Our further assertion is an exact Borel matching under the hypotheses of the paper. We make no such assertion for the special linear action on the two-coordinate sphere in characteristic zero.

[Scope and literature search](literature.md) · [Formal statement audit](formal-review.md) · [All theorem types and replay log](verification.txt)

## What Lean establishes

**The central implication is machine checked.** Two mathematical inputs remain explicit hypotheses of the Euclidean theorem. The papers give written arguments and references for the analytic inputs. The project includes further verified lemmas without claiming end-to-end formalization of either manuscript.

[Problem 466](https://www.proofatlas.ai/open-problems/#problem-borel-equidecomposition-of-equal-measure-bounded-borel-sets-in-r3) asks about two bounded Borel sets of equal volume in three dimensions, each with nonempty interior. The conclusion in Lean requires a finite partition of the entire first set into Borel pieces and a partition of the entire second set by their images under orientation-preserving rigid motions. No residual points may be discarded. The Euclidean reduction also works in every positive dimension in which the inputs hold.

Read pages 1–4 of the main manuscript, then open [Euclidean.lean](Borel/Euclidean.lean) at `problem466_of_inputs`. The two hypotheses at the front of the theorem have the following meanings.

| Lean hypothesis | Mathematical statement | Where the paper gets it |
|---|---|---|
| `MeasurableInput 3` | Such pairs already admit a finite equidecomposition with Lebesgue measurable pieces. Those pieces can include arbitrary subsets of null sets. | [Grabowski, Máthé and Pikhurko, Theorem 1.2](https://arxiv.org/pdf/1601.02958v6#page=2) |
| `RigidityInput 3` | Some finite family of proper motions forces every invariant nonnegative finitely additive charge on bounded Borel sets, normalized on the closed unit cube, to vanish on bounded Borel null sets. | [Slutsky, Theorem B](https://arxiv.org/pdf/2611.24066v1#page=2), specifically Theorems 5.8 and 6.2 and Lemma 6.12. This uses the classical existence of a finite rotation family with spectral gap on the two-sphere. |

The distinction between Lebesgue and Borel measurability is central. Inspect [Cores.lean](Borel/Cores.lean) for the input predicate, [Rigidity.lean](Borel/Rigidity.lean) for the precise charge hypothesis, [Repair.lean](Borel/Repair.lean) for the output and [Scale.lean](Borel/Scale.lean) for the permitted motions. The output requires a determinant-one linear isometry followed by a translation. The scale changes occur only inside the proof.

## Proof guide

The Lean source comprises **4,280 lines across 30 modules** including imports, comments and blank lines. [Borel.lean](Borel.lean) lists the key declarations and prints their exact types and axiom dependencies.

| Files | What they establish |
|---|---|
| [Cores](Borel/Cores.lean), [Countable](Borel/Countable.lean), [Saturation](Borel/Saturation.lean) | Take Borel cores, construct a countable subsystem and close the exceptional set under motions and scale changes. |
| [Rigidity](Borel/Rigidity.lean), [Folding](Borel/Folding.lean), [Duality](Borel/Duality.lean) | Normalize on the closed cube, transport a hypothetical charge by tiling, apply Hahn–Banach, round the coefficients and prove a strict integer imbalance at every exceptional point. |
| [Slots](Borel/Slots.lean), [Scale](Borel/Scale.lean) | Inject D+1 labelled copies into D using measurable choices, iterate for any finite number of copies and keep the same target count at smaller scales. |
| [GridCover](Borel/GridCover.lean), [Cube](Borel/Cube.lean), [Tower](Borel/Tower.lean) | Construct the integer tiling, including faces, fold bounded sets and transport the grid under powers of 1/5. |
| [Balls](Borel/Balls.lean), [Packing](Borel/Packing.lean), [Repair](Borel/Repair.lean) | Fit the output labels in disjoint cells, obtain injections in both directions and use a Borel Cantor–Bernstein partition with finitely many motions. |
| [Combine](Borel/Combine.lean), [Euclidean](Borel/Euclidean.lean) | Assemble the abstract upgrade and specialize to Euclidean space with its Borel σ-algebra and Lebesgue volume. |
| [WordDigits](Borel/WordDigits.lean), [WordLower](Borel/WordLower.lean) | Establish the digit recurrence and the residue estimate for translations, and the explicit logarithmic lower bound for two balls. |
| [Uniform](Borel/Uniform.lean) | Deduce uniform constants for doubling on invariant null cells by a countable union, then prove a cost bound linear in the number of parallel doubling rounds under subadditive costs. |
| [WordUpper](Borel/WordUpper.lean), [WordUpperScale](Borel/WordUpperScale.lean), [WordUpperBound](Borel/WordUpperBound.lean) | Construct short words for grid translations, bound conjugation of an entire word and combine the bounds. The last theorem assumes the product form and scale inequality for the motions used. It does not construct the expansion matching or choose the scale. |
| [Stable](Borel/Stable.lean) | Adjoin a common ball, prove the pointwise indicator identity and prove equality for abelian-group-valued valuations invariant under all proper motions, under the two Euclidean hypotheses. The fixed-subgroup statement is in the paper. |
| [Traffic](Borel/Traffic.lean) | Fold any finite family of already matched sheets, and prove the integer obstruction and the real list bound 1 ≤ size × ε given the local sign pattern. |
| [Orbit](Borel/Orbit.lean) | For divergence M on a nonempty set closed under positive arrows, an incoming cap ε implies M ≤ (number of moves − 1) × ε. The choice of an orbit and balanced sign is in the written proof. |
| [SignBalance](Borel/SignBalance.lean), [RealFlow](Borel/RealFlow.lean) | On a probability space with measurable cuts, represent every balanced unit function by a pointwise convex sign series. Produce the real flow from the sign-flow hypothesis for a fixed family of partial bijections. Measurable cuts are proved from a measurable coordinate with null levels. |
| [Shear](Borel/Shear.lean) | Prove the two-shear inequality and gap greater than 1/5 from the height laws, translation estimates and near-invariance inequalities on dual mass. The Fourier reduction is written mathematics. |
| [Unipotent](Borel/Unipotent.lean) | Verify the three-parameter matrix factorization in §9 of the local-field paper over any field under the determinant and denominator conditions. |

Joint dependence on a Borel parameter, rank control, the passage from geometric matching to the indexed sheet hypotheses, the entire flow existence theorem, the free-action construction, and the full local-field classification remain written proofs.

Lean 4.28.0 compiled all 30 modules. The bundled `leanchecker` replayed their declarations against the imports. The [transcript](verification.txt) prints the final theorem type, both hypotheses and the standard axioms used. The theorem depends only on `propext`, `Classical.choice` and `Quot.sound`. Its two mathematical hypotheses are arguments in its type and therefore are absent from this axiom list. The local sources contain no `sorry`, extra axiom declarations or `native_decide`. This was a kernel replay of this project's declarations with the mathlib imports supplied. It did not rebuild the foundations of mathlib or use a separate proof assistant.

## Reproduce

The executable artifact is the Lean project in this directory. The PDFs, LaTeX files, Lean sources, build records and replay script match [BorelCompression at b8a9e2b04](https://github.com/WillyNilsson/BorelCompression/tree/b8a9e2b040dd501c06271d15eb9359440f3bb1ae). The [earlier command](verify.py) also runs the current verifier. Its default target is `Borel`. The [local replay script](replay_lean.py) is an optional additional check that requires a configured Lean and Lake environment. A standalone Python interpreter cannot run the proofs.

For the Euclidean manuscript, inspect `BorelRepair.problem466_of_inputs` with its two hypotheses and `BorelRepair.traffic_orbit_unit` with its flow assumptions. For the local-field manuscript, inspect `Shear.inequality`, `Shear.gap` and `SmallCell.factor`. The [transcript](verification.txt) gives the full statements. These declarations cover specific parts of the two papers.

Use the pinned toolchain in [lean-toolchain](lean-toolchain) and the [pinned mathlib revision](https://github.com/leanprover-community/mathlib4/tree/8f9d9cff6bd728b17a24e163c9402775d9e6a365). With Lean via elan, Git, Python 3 and network access to the dependency repositories, run in this directory.

~~~sh
sha256sum -c SHA256SUMS
MATHLIB_CACHE_GET_URL=https://cache.mathlib.org/mathlib4-master lake exe cache get
lake build
lake env python3 -I replay_lean.py
~~~

The cache command uses mathlib's public cache host. The last command builds the local sources again in a temporary directory, treats warnings as errors, checks the axiom reports and runs `leanchecker --verbose Borel`. It exits on a failed check. The order of module replay can vary. The archive excludes binary build products. In this workspace the dependencies were staged from the pinned source archives and official compiled cache. [Lake's build](lake-build.txt) used local path overrides to these copies. The [separate rebuild](verification.txt) used the same dependencies and a clean copy of all project sources.


To rebuild the PDFs, run pdfLaTeX three times for each manuscript in this directory.

~~~sh
for source in paper fields
do
  for pass in 1 2 3
  do
    pdflatex -interaction=nonstopmode -halt-on-error "$source.tex" || exit 1
  done
done
~~~

Both manuscripts use TeX Live with the packages listed in their preambles. Run the file integrity check before rebuilding the PDFs, since PDF timestamps can change.
