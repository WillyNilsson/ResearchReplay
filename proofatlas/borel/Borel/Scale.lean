import Borel.Repair
import Borel.Slots
import Mathlib.Topology.MetricSpace.DilationEquiv
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.LinearAlgebra.Determinant

/-!
# Transporting a finite compression to a smaller scale

Conjugation affects the available moves and preserves both the source and
the destination label sets. In a real normed space, conjugating an affine
motion by scalar multiplication changes only its translation part.
-/

open Set Function

namespace Slots

/-- Transport a piecewise compression along a bimeasurable change of variables.
The new list of moves is indexed by exactly the same finite type. -/
theorem Reduces.conjugate {X : Type*} [MeasurableSpace X] {I J : Type}
    {M : (X → X) → Prop} {A : Set X} (h : Reduces A M I J)
    (e : X ≃ᵐ X) (hn : ∀ f, M f → M (e ∘ f ∘ e.symm)) :
    Reduces (e '' A) M I J := by
  obtain ⟨L, hL, u, r, hu, mu, hr, ht, hi⟩ := h
  let v : L → X → X := fun l => e ∘ u l ∘ e.symm
  let s : I → X → J × L := fun i x => r i (e.symm x)
  have he (i : I) (x : X) : realize v s (i, e x) =
      ((realize u r (i, x)).1, e (realize u r (i, x)).2) := by
    simp [realize, v, s]
  refine ⟨L, hL, v, s, fun l => hn _ (hu l),
    fun l => e.measurable.comp ((mu l).comp e.symm.measurable),
    fun i k => (hr i k).preimage e.symm.measurable, ?_, ?_⟩
  · rintro ⟨i, x⟩ ⟨_, y, hy, hx⟩
    change e y = x at hx
    subst x
    rw [he]
    exact ⟨mem_univ _, _, (ht (x := (i, y)) ⟨mem_univ _, hy⟩).2, rfl⟩
  · rintro ⟨i, x⟩ ⟨_, a, ha, hx⟩ ⟨j, y⟩ ⟨_, b, hb, hy⟩ eq
    change e a = x at hx
    change e b = y at hy
    subst x y
    rw [he, he] at eq
    have hij := hi (x₁ := (i, a)) (x₂ := (j, b)) ⟨mem_univ _, ha⟩ ⟨mem_univ _, hb⟩
      (Prod.ext (Prod.mk.inj eq).1 (e.injective (Prod.mk.inj eq).2))
    exact Prod.ext (Prod.mk.inj hij).1 (congrArg e (Prod.mk.inj hij).2)

end Slots

namespace BorelRepair

/-- The label bound D does not change under conjugation. The change of
variables itself need not belong to the motion system. -/
theorem scale {X : Type*} [MeasurableSpace X] {G : Motions X} {A : Set X}
    {m D : ℕ} (e : X ≃ᵐ X) (hn : ∀ f, G.allow f → G.allow (e ∘ f ∘ e.symm))
    (h : Slots.Reduces A G.allow (Fin m) (Fin D)) :
    Slots.Reduces (e '' A) G.allow (Fin m) (Fin D) :=
  h.conjugate e hn

/-- A similarity transports any isometry to an isometry. -/
theorem similarity_isometry {X : Type*} [PseudoEMetricSpace X]
    (e : X ≃ᵈ X) {f : X → X} (hf : Isometry f) : Isometry (e ∘ f ∘ e.symm) := by
  intro x y
  simp only [comp_apply]
  rw [Dilation.edist_eq e, hf, ← Dilation.edist_eq e, e.apply_symm_apply, e.apply_symm_apply]

section Scalar

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {c : ℝ}

/-- The concrete scalar conjugate preserves distance in a real normed space. -/
theorem scalar_isometry (hc : c ≠ 0) {f : X → X} (hf : Isometry f) :
    Isometry (fun x => c • f (c⁻¹ • x)) := by
  apply isometry_iff_dist_eq.mpr
  intro x y
  rw [dist_smul₀, hf.dist_eq, ← dist_smul₀, smul_inv_smul₀ hc, smul_inv_smul₀ hc]

/-- Every condition on the linear part, in particular being a proper
rotation, survives the conjugation unchanged. -/
theorem scalar_affine (hc : c ≠ 0) (U : X →ₗ[ℝ] X) (v x : X) :
    c • (U (c⁻¹ • x) + v) = U x + c • v := by
  rw [smul_add, map_smul, smul_inv_smul₀ hc]

end Scalar

end BorelRepair

namespace BorelRepair

variable (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X]

/-- Multiplication by a nonzero real is a Borel automorphism. -/
noncomputable def dilate {c : ℝ} (hc : c ≠ 0) : X ≃ᵐ X where
  toEquiv := ⟨fun x => c • x, fun x => c⁻¹ • x, inv_smul_smul₀ hc, smul_inv_smul₀ hc⟩
  measurable_toFun := (continuous_const_smul c).measurable
  measurable_invFun := (continuous_const_smul c⁻¹).measurable

/-- Translates of determinant-one linear isometries. These are precisely
the proper rigid motions when X is a finite-dimensional Euclidean space. -/
def properMotions : Motions X where
  allow f := ∃ (U : X ≃ₗᵢ[ℝ] X) (v : X),
    LinearEquiv.det U.toLinearEquiv = 1 ∧ ∀ x, f x = U x + v
  ident := by
    refine ⟨1, 0, ?_, fun x => ?_⟩
    · exact map_one (LinearEquiv.det : (X ≃ₗ[ℝ] X) →* ℝˣ)
    · exact (add_zero x).symm
  mul := by
    rintro f g ⟨U, v, hu, hf⟩ ⟨V, w, hv, hg⟩
    refine ⟨U * V, U w + v, ?_, ?_⟩
    · change LinearEquiv.det (U.toLinearEquiv * V.toLinearEquiv) = 1
      rw [map_mul, hu, hv, one_mul]
    · intro x
      rw [comp_apply, hf, hg, map_add, add_assoc]
      rfl
  measurable := by
    rintro f ⟨U, v, _, hf⟩
    rw [show f = (fun x => U x + v) from funext hf]
    exact (U.continuous.add continuous_const).measurable
  inv := by
    rintro f ⟨U, v, hu, hf⟩
    refine ⟨fun x => U.symm (x - v), ⟨U.symm, -U.symm v, ?_, ?_⟩, ?_, ?_⟩
    · change LinearEquiv.det U.toLinearEquiv⁻¹ = 1
      rw [map_inv, hu, inv_one]
    · intro x
      simp only [sub_eq_add_neg, map_add, map_neg]
    · intro x
      simp only [hf, add_sub_cancel_right, U.symm_apply_apply]
    · intro x
      simp only [hf, U.apply_symm_apply, sub_add_cancel]

variable {X} {c : ℝ}

@[simp] theorem dilate_apply (hc : c ≠ 0) (x : X) : dilate X hc x = c • x := rfl
@[simp] theorem dilate_symm_apply (hc : c ≠ 0) (x : X) :
    (dilate X hc).symm x = c⁻¹ • x := rfl

theorem proper_isometry {f : X → X} (hf : (properMotions X).allow f) : Isometry f := by
  obtain ⟨U, v, _, h⟩ := hf
  apply isometry_iff_dist_eq.mpr
  intro x y
  rw [h, h, dist_add_right, U.isometry.dist_eq]

theorem proper_translation (v : X) : (properMotions X).allow (fun x => x + v) :=
  ⟨1, v, map_one (LinearEquiv.det : (X ≃ₗ[ℝ] X) →* ℝˣ), fun _ => rfl⟩

theorem proper_conjugate (hc : c ≠ 0) (f : X → X) (hf : (properMotions X).allow f) :
    (properMotions X).allow (dilate X hc ∘ f ∘ (dilate X hc).symm) := by
  obtain ⟨U, v, hu, hf⟩ := hf
  refine ⟨U, c • v, hu, fun x => ?_⟩
  simp only [comp_apply, dilate_apply, dilate_symm_apply, hf, smul_add, map_smul,
    smul_inv_smul₀ hc]

/-- The same D works in the scaled cell when the exceptional set is invariant
under the scalar dilation. All terminal moves still have determinant one. -/
theorem proper_scale {Y Q : Set X} {m D : ℕ} (hc : c ≠ 0)
    (hy : dilate X hc '' Y = Y)
    (h : Slots.Reduces (Y ∩ Q) (properMotions X).allow (Fin m) (Fin D)) :
    Slots.Reduces (Y ∩ (dilate X hc '' Q)) (properMotions X).allow (Fin m) (Fin D) := by
  have ht := scale (G := properMotions X) (dilate X hc) (proper_conjugate hc) h
  rw [image_inter (dilate X hc).injective, hy] at ht
  exact ht

end BorelRepair
