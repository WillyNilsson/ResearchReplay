# Formal statement audit for ProofAtlas 466

**Verdict.** I found no mismatch between the requested three-dimensional Borel conclusion and the conclusion of [problem466_of_inputs](Borel/Euclidean.lean). Lean checks the implication from two explicit mathematical hypotheses. Both have identifiable sources. Neither is proved by that implication. The source comparison here is a separate model review, with no external human review or claim of priority.

## What the theorem says

- The problem in [Marks, §4 after Theorem 4.1](https://math.berkeley.edu/~marks/papers/measurable_graph_comb.pdf) concerns bounded Borel sets of equal Lebesgue measure and nonempty interiors in three dimensions. The Lean statement has exactly those set hypotheses. The two extra arguments at the beginning are the mathematical inputs discussed below.
- The ambient type is `EuclideanSpace ℝ (Fin 3)`. I checked the instances in Lean. `PiLp.borelSpace 2` identifies the ambient measurable sets with Borel sets. The volume instance is `measureSpaceOfInnerProductSpace`, Lebesgue volume defined via an orthonormal basis. In contrast, the input predicate `NullMeasurableSet` uses the completion. Printing this definition with implicit arguments hidden can conceal that distinction.
- In [Repair.lean](Borel/Repair.lean), `Equidecomp` asks for a **finite** index type, pieces, and corresponding maps. `Tiles` requires measurability, inclusion, coverage of every point and uniqueness of the index. The target pieces are the actual images of the source pieces. Empty pieces can be discarded. There are no almost-everywhere qualifications in the conclusion.
- In [Scale.lean](Borel/Scale.lean), `properMotions` consists of a real linear isometric equivalence of determinant one followed by a translation. The final maps cannot smuggle in a dilation or reflection.

## Where the assumptions come from

1. **MeasurableInput 3.** [Grabowski, Máthé and Pikhurko, §1.1 and Theorem 1.2](https://arxiv.org/pdf/1601.02958v6#page=2) give an exact finite decomposition by orientation-preserving motions with Lebesgue measurable pieces for these sets. Each set covers an open set by its own identity image. The input in [Cores.lean](Borel/Cores.lean) asks for this completed-measure version. It allows arbitrary subsets of Lebesgue null sets inside the pieces. It does not assume the Borel strengthening.
2. **RigidityInput 3.** Choose a finite symmetric set of rotations with a spectral gap on the two-sphere, using the classical existence theorem stated in [Slutsky, Theorem 5.8](https://arxiv.org/abs/2611.24066v1). Use that set about two distinct centres. The union is finite and consists of proper motions. [Theorem B, two-centre form](https://arxiv.org/pdf/2611.24066v1#page=2), stated precisely as Theorem 6.2, applies to charges invariant under this family. Its bounded-null-set consequence, Lemma 6.12, suffices. The input in [Rigidity.lean](Borel/Rigidity.lean) only asks that such charges vanish on bounded Borel null sets. The function is real valued and declared on all sets for convenience. Restricting it to bounded Borel sets meets the paper's domain and nonnegativity conditions. The normalization is on the **closed** cube. The subsequent conversion to the half-open cube is proved in Lean. No equidecomposition is assumed in this input.

## What I checked

I re-elaborated [Euclidean.lean](Borel/Euclidean.lean) against the compiled dependencies and inspected the final type, the predicate definitions and the active measure instances. Lean reported only `propext`, `Classical.choice` and `Quot.sound` from `#print axioms BorelRepair.problem466_of_inputs`. The two hypotheses are arguments in the type and therefore do not appear in that axiom list.

One possible pitfall is invariance of the exceptional set under **all** proper motions, which would force it to be empty or the whole space. The proof uses [Countable.lean](Borel/Countable.lean) to build a countable subsystem containing the initial moves, integer shifts and finite rigidity family. It closes the system under inverses, composition and conjugation by the specified scales. [Saturation.lean](Borel/Saturation.lean) also closes the null set under the changes of scale in both directions. The proper-motion group is enlarged again only for the final conclusion.

## Next formal milestone

A shorter target than formalizing both cited papers in full is to supply `OffNull` directly, using the essentially Borel matching in Grabowski, Máthé and Pikhurko, Theorem 1.6(i), and to stop the rigidity proof at Lemma 6.12. The revised file includes the entry point `euclidean_upgrade_offNull` for exactly that purpose. The three-dimensional expansion argument in §6.5.2 of the first paper and the rigidity proof can share the spectral gap on the two-sphere. Deriving that common spectral gap remains a substantial independent project. The present code size alone cannot predict its cost.
