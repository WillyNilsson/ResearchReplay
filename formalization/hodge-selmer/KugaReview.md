# Which part of the Kuga–Satake test is verified?

**Decision for mathematical review.** The proof of the stabilizer equality on field-valued points is formal. The next steps with the most bearing on Theorem `thm:one` are the image of the Hodge group after scalar extension and the application of tensor recognition. A further check of Clifford multiplication alone would leave both questions unchanged.

Source [applications.tex, lines 32–39 and 87–148](https://github.com/WillyNilsson/ResearchReplay/blob/32e9b0d55338393f21e27ab25af60902a5606a34/gln-research/hodge/four-factors/applications.tex#L87-L148), at `32e9b0d55338393f21e27ab25af60902a5606a34`. The paper works over an algebraic closure for the stabilizer calculation. The letter K below denotes the scalar field of the Lean calculation. It is distinct from the manuscript's endomorphism field E.

## The checked conclusion

[Nilsson.Kuga.four_slots](Nilsson/KugaFour.lean) quantifies over each invertible K-linear u on W = C(Q). It says that u belongs to the subgroup H **if and only if** both conditions hold.

1. For every Z in W ⊗ W fixed by v ⊗ v for all v in H, the tensor Z is fixed by u ⊗ u.
2. The tensor `fourth Q hn D` in (W ⊗ W) ⊗ (W ⊗ W) is fixed by u in all four slots.

Thus H itself fixes the tensor, and no additional point can fix the indicated tensors. The input space of length-two tensors means **all** H-invariants over K. The Lean theorem makes no claim that a particular rational list spans these invariants after extension. The tensor lives in four factors and need not be alternating. The one-variety class in `cor:oneclass` is a further assertion.

## Every hypothesis

The exact Lean types are in [the input report](logs/kuga-inputs.log). The representation W is Mathlib's Clifford algebra of the supplied Q. The comparison group H can be any subgroup of its invertible linear maps. Algebraicity, reductivity or connectedness of H are not Lean hypotheses.

| Input | Meaning | Where it enters |
|---|---|---|
| K, T, Q, `hn` | Arbitrary characteristic-zero field, finite-dimensional K-space, quadratic form, and injectivity of x ↦ polar(Q)(x,−). | Constructs the projector, detects Clifford vectors and proves the even center is scalar. |
| D | A K-linear isomorphism W → Wᵛ. The pairing is D(x)(y). No positivity, parity of the weight, Hodge decomposition or signature is encoded. | Identifies W ⊗ W with End W by x ⊗ y ↦ (z ↦ D(x)(z)y). |
| `Data.nz` | The linear map underlying D is nonzero. This is redundant for an isomorphism on the nonzero regular module, but is an explicit parameter of the more general bilinear-form lemma. | Rules out scalar lifts with square different from 1. |
| `Data.neg` | −id belongs to H. | Absorbs the sign between lifts. |
| `Data.sym` | Every v in H preserves D, satisfies v(ab) = v(a)b for all a,b in W, and commutes with the grading involution. | Supplies invariant endomorphisms and the polarization. No such relations are assumed for an arbitrary tensor stabilizer u. |
| `Data.proj` | For every v in H, some g in GL(T) satisfies v Lₓ v⁻¹ = L(gx) for every x. | Gives an action on T. Its uniqueness and isometry property are proved. |
| N, S, p, q and `Data.adj` | A subspace N, a family of subspaces Sᵢ, and a family of pairs pⱼ,qⱼ. Each pair consists of idempotents with both mixed products zero and B(pⱼx,y) = B(x,qⱼy) for B = polar(Q). | Specifies the fixed part and the real and CM tests. Either index type can be empty. No spanning or direct-sum hypothesis on the combined families is built in. |
| `Data.image`, forward implication | Whenever g is induced by a member of H, g preserves Q, fixes N pointwise, preserves each Sᵢ with determinant one, and preserves each of the two fixed spaces of each pⱼ,qⱼ. | The corresponding vectors, volumes and skew operators are invariant for the proposed image. |
| `Data.image`, reverse implication | Every isometry of T satisfying exactly those block conditions is induced by some v in H. | This is the substantial classification and **surjectivity** input. It supplies the comparison lift only after the arbitrary tensor stabilizer has been shown to satisfy the block conditions. |

The image equivalence concerns actions on T. It does not involve the projector, the collection of fixed tensors or the statement that a proposed stabilizer lies in H. The proof uses the reverse direction once for existence of a lift. Recovering a sign ambiguity on W is still necessary.

## Comparison with the manuscript

| Lines | What Lean proves | Boundary |
|---|---|---|
| 87–99 | Constructs the trace-orthogonal projector, its range, idempotence and uniqueness, and its polarized tensor. It proves 2 tr(LₓLᵧ) = dim(W) · polar(Q)(x,y). | Taking K = ℚ gives the rational construction. Matching the rational and extended realizations and interpreting H-invariance as Hodge type require the realization and descent statements. |
| 109–116 | Recovers preservation of D and commutation with every H-endomorphism from all invariant two-tensors. Fixing the fourth tensor induces a unique isometry of T. | For the whole-space determinant the abstract proof only needs the listed block tests. The oriented-volume lemma is available for T itself whenever the image has determinant one. |
| 118–129 | Transfers fixed vectors and individual volumes, including identification of each subspace by wedge annihilation and the determinant calculation. The Clifford–exterior comparison is proved equivariant by contraction. | Identification of the actual fixed part and real eigenspaces is external. |
| 129–136 | Builds the Clifford element for a skew operator, detects the operator by its commutator and recovers both factors. The separately checked `inverse_transpose` proves duality and the inverse-transpose action. | The main theorem uses stability of the factors in the image description. The identification of this image with a product of general linear groups is a use of the classification. |
| 138–147 | After lifting, proves uniqueness up to sign by right linearity, parity, a direct proof of scalarity of the even center and the nonzero pairing. | Surjectivity itself and −id in H come from the data. The concluding invocation of `lem:tannaka` is outside the stabilizer theorem. |

## Steps needed for the geometric conclusion

1. Construct the rational K3-type Hodge structure with its polarization, T = T₀ ⊥ N, the weight-one Clifford Hodge structure and its abelian realization. Relate the circle and grading to the actual right multiplications, sign and polarization in `Data`. The period-plane and signature conditions in the manuscript belong here.
2. Over the chosen algebraic closure identify the Hodge group on T by Zarhin's theorem. For totally real multiplication choose the individual eigenspaces as Sᵢ. For CM choose the adjoint conjugate projections. Prove that the image of the weight-one group is exactly that group, including surjectivity on geometric points. This requires the spin lift and the algebraic image and minimality arguments. It is stronger than containment.
3. Identify rational Hodge tensors with Hodge-group invariants and justify extension of scalars for the invariant spaces, the tensor projector and its polarization. Apply [tensor recognition, Lemma `lem:tannaka`](https://github.com/WillyNilsson/ResearchReplay/blob/32e9b0d55338393f21e27ab25af60902a5606a34/gln-research/hodge/four-factors/tannaka.tex#L33-L68), including rational tensor operations, the adjoint and splitting argument and neutral Tannakian duality. Equality of the point stabilizers alone is not a proof of generation by a prescribed tensor calculus.
4. For algebraicity use the degree-two Hodge theorem, Künneth and polarization identifications, and closure under the specified operations by algebraic correspondences. The reverse implication uses the codimension-two class on the fourth power. No unconditional algebraicity of that class or correspondence to a K3 surface is proved.

See [Kuga.md](Kuga.md) for individual modules and exact proof names. In particular `Compatible.by_unit`, `inverse_transpose`, `tensor_formula` and the parity equivalence are useful supporting statements. The proof of `four_slots` can use right linearity, the operator definition of the tensor and the block conditions directly. The focused export only contains the declarations reached by its proof, and the per-module checks cover the supporting statements as well.

## Focused replay of the exact theorem

In addition to the general project checks, one export used only this root. The [Lean kernel](logs/kuga-kernel.log) accepted the proof. [Lean4Lean](logs/kuga-independent.log) independently checked **22,009** declarations including transitive dependencies. The [export digest](logs/kuga-export.log) identifies the file. The [local dependency map](logs/kuga-dependencies.tsv) was read from the expression and declaration records of this export. The map includes 142 explicitly named declarations from 26 project modules, including those referenced through generated helpers. The [23 other declarations](logs/kuga-supporting.tsv) in the original 29-module Kuga–Satake checkpoint receive separate module checks. The [full local audit](logs/kuga-audit.log) gives the signatures and axiom lists of all 165 explicit declarations. The root depends on `propext`, `Classical.choice`, and `Quot.sound`.

To replay this single theorem after building the project, run

```bash
lake env leanexport Nilsson.KugaFour -- Nilsson.Kuga.four_slots > .lake/four-slots.ndjson
leanchecker --from-export .lake/four-slots.ndjson
lean4lean --import .lake/four-slots.ndjson
```

The exact root is independent of the additional proof modules brought into the full project. Regeneration may change the serialization order of the declaration export.
