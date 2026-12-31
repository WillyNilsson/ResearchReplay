# Kuga–Satake and one length-four tensor

The source is [four-factors/applications.tex](https://github.com/WillyNilsson/ResearchReplay/blob/32e9b0d55338393f21e27ab25af60902a5606a34/gln-research/hodge/four-factors/applications.tex), equation `eq:projector` and Theorem `thm:one`, with the dual-basis formula and parity step from [oneclass.tex](https://github.com/WillyNilsson/ResearchReplay/blob/32e9b0d55338393f21e27ab25af60902a5606a34/gln-research/hodge/four-factors/oneclass.tex), Corollaries `cor:oneclass` and `cor:even`. The namespace is `Nilsson.Kuga`. These proofs use Mathlib's Clifford algebra of the actual quadratic form.

## The exact stabilizer

[**four_slots**](Nilsson/KugaFour.lean) is the main result. Let K be any field of characteristic zero, T a finite-dimensional K-space, Q a quadratic form whose polar map is injective, W = C(Q) its full Clifford algebra, and D a K-linear isomorphism W → Wᵛ. For any subgroup H of GL(W), and any u in GL(W), it proves under the hypotheses below that

> u belongs to H if and only if u fixes every H-invariant tensor in W ⊗ W and the one tensor `fourth Q hn D` in (W ⊗ W) ⊗ (W ⊗ W).

All actions on tensor products are diagonal actions. Both directions are formal. Preserving the polarization and commuting with the commutant are consequences of fixing two-slot tensors. The four-slot tensor is constructed from Q and D, independently of H.

[**Data**](Nilsson/KugaRecognition.lean) has the following hypotheses.

* The pairing D is nonzero and H contains −1. Each member of H preserves D, commutes with every right multiplication on W, and commutes with the grading involution.
* Every v in H induces a g in GL(T) with v Lₓ v⁻¹ = L(gx) for all x in T, where L is left Clifford multiplication.
* There is a subspace N of T, a family S of subspaces indexed by I and a family of pairs of endomorphisms p,q indexed by J. In each pair, p and q are idempotent, their products in both orders are zero, and they are adjoint under the polar form. Either index type may be empty.
* The image on T consists **exactly** of the isometries of Q fixing N pointwise, stabilizing every Sᵢ with determinant one there, and preserving the fixed spaces of both members of every pair. In particular every such isometry has a lift in H. This is the classified image input. It mentions neither the trace projector nor the group fixing the tensors.

For the totally real case use Sᵢ equal to the individual eigenspaces and J empty. For the CM case use I empty and the conjugate pairs of eigenspace projectors. `inverse_transpose` in [KugaCMTranspose](Nilsson/KugaCMTranspose.lean) constructs the duality between their images and proves the precise inverse-transpose formula. The determinant on T can also be detected by taking T itself among the oriented spaces.

## Construction and proof map

1. [KugaRegular](Nilsson/KugaRegular.lean) gives dim W = 2^dim T. [KugaTrace](Nilsson/KugaTrace.lean) proves 2 tr(LₓLᵧ) = dim(W) · polar(Q)(x,y). [KugaProjector](Nilsson/KugaProjector.lean) constructs the unique trace-orthogonal projection `projector` onto L(T), proves idempotence, range and trace symmetry, and tests the residual against every Lᵧ. [KugaAd](Nilsson/KugaAd.lean) gives the two-way normalizer criterion and uniqueness and orthogonality of the induced g.
2. [KugaNatural](Nilsson/KugaNatural.lean) proves equivariance of Mathlib's identification with the exterior algebra by contraction. [KugaWedge](Nilsson/KugaWedge.lean) and [KugaVolume](Nilsson/KugaVolume.lean) show that a decomposable nonzero volume determines its subspace by wedge annihilation and that fixing the volume is equivalent to determinant one on that space. [KugaSubspace](Nilsson/KugaSubspace.lean) transfers this and pointwise vector invariance through the commutant.
3. [KugaContraction](Nilsson/KugaContraction.lean) proves invariance of the contraction of the inverse form against any bilinear map. [KugaBivector](Nilsson/KugaBivector.lean) constructs the element of W for a skew operator A. Its commutator with x is exactly the image of Ax. [KugaSkewFix](Nilsson/KugaSkewFix.lean) transfers invariance of A. [KugaCMRecover](Nilsson/KugaCMRecover.lean) constructs the skew operator p−q and recovers the two factors separately.
4. Right linearity gives left multiplication by a unit. The quotient of two compatible lifts of the same g is even and central. [KugaCenter](Nilsson/KugaCenter.lean) proves scalarity by removing one nonisotropic orthogonal generator at a time. [KugaRegular](Nilsson/KugaRegular.lean) supplies the required basis from nondegeneracy. [KugaSign](Nilsson/KugaSign.lean) cuts the scalar ambiguity to precisely the two allowed signs. [KugaRecognition](Nilsson/KugaRecognition.lean) assembles the group argument in `stabilizer`.
5. [KugaTraceDual](Nilsson/KugaTraceDual.lean) builds an equivariant isomorphism End(W) ⊗ End(W) → End(End(W)) by trace contraction. [KugaTensor](Nilsson/KugaTensor.lean) proves that the projector corresponds to (1/dim W) ∑ Lᵦ ⊗ Lᵦᵛ in any basis, with the dual basis for polar(Q)/2. [KugaPolarize](Nilsson/KugaPolarize.lean) converts this to four ordinary slots. [KugaPolarDual](Nilsson/KugaPolarDual.lean) recovers preservation of the pairing from the inverse pairing tensor. [KugaFour](Nilsson/KugaFour.lean) proves the stated tensor stabilizer equality.
6. [KugaParity](Nilsson/KugaParity.lean) proves that a nonzero regular space contains a nonisotropic vector. Right multiplication by that vector gives an equivariant linear equivalence between the +1 and −1 eigenspaces of the grading involution. This is also proved for any pair of opposite eigenvalues.

## What remains external

The construction of the Hodge structure on W, the left-circle description of its symmetries, the projection and lifting assertion, Zarhin's classification on T and compatibility with scalar extension are inputs. From the stabilizer equality, a geometric application still needs tensor recognition (Lemma `lem:tannaka`), rational descent of invariants and the cycle-class interpretation of the allowed operations. No algebraicity of the projector, surface correspondence or Hodge conjecture follows unconditionally. The four-slot assertion alone does not put the tensor in the alternating fourth power. The spin decompositions, alternating placement, cyclic-vector descent and small-dimensional invariant theory of the two corollaries are further steps.

```bash
lake build Nilsson.KugaFour Nilsson.KugaCMTranspose Nilsson.KugaParity
```
