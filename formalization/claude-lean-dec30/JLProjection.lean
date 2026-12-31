import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dimension.LinearMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# JLProjection: the complementation lemma

Setting (real scalars).
* `E` is a normed space and `H` is a subspace.
* `P : E → E` is a linear projection onto `H`: it maps into `H` and fixes `H`.
* `z : Fin m → E` are the lifted vectors.
* `Q : E → E` is linear. It maps `H` into `H`, is idempotent on `H`, has norm
  at most `L` on `H`, and kills every `P z_j`.
* Every `x` admits `w` in `span {z_j}` with `‖w‖ ≤ 4‖x‖` and `x - w ∈ H`.

Conclusion. `T = Q ∘ P` is idempotent, has norm at most `5L`, and has range
`Q(H)`.

Codimension statement. Assume `E` is finite dimensional and
`ker Q ∩ H = span {P z_j}`. Then

  `dim (range T) + dim (span {P z_j}) = dim H`,

and so `codim (range T) ≤ codim H + m`.

The Hilbert-space construction of `Q` in the manuscript, namely the
orthogonal projection onto the complement of the span of the `P z_j`, is
not formalized here. It enters only through the stated hypotheses on `Q`.
-/

namespace JLProjection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma range_comp_eq (H : Submodule ℝ E) (P Q : E →ₗ[ℝ] E)
    (hPH : ∀ x, P x ∈ H) (hPid : ∀ h ∈ H, P h = h) :
    LinearMap.range (Q ∘ₗ P) = H.map Q := by
  have hP : LinearMap.range P = H := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      exact hPH x
    · intro h hh
      exact ⟨h, hPid h hh⟩
  rw [LinearMap.range_comp, hP]

-- Scope: QP is a projection with range Q(H) and norm ≤ 5L (no finite dimensionality needed).
theorem complement_projection (H : Submodule ℝ E) (P Q : E →ₗ[ℝ] E) {m : ℕ}
    (z : Fin m → E) (L : ℝ) (hL : 0 ≤ L)
    (hPH : ∀ x, P x ∈ H) (hPid : ∀ h ∈ H, P h = h)
    (hQH : ∀ h ∈ H, Q h ∈ H) (hQQ : ∀ h ∈ H, Q (Q h) = Q h)
    (hQnorm : ∀ h ∈ H, ‖Q h‖ ≤ L * ‖h‖)
    (hQz : ∀ j, Q (P (z j)) = 0)
    (hlift : ∀ x : E, ∃ w ∈ Submodule.span ℝ (Set.range z),
      ‖w‖ ≤ 4 * ‖x‖ ∧ x - w ∈ H) :
    (∀ x, (Q ∘ₗ P) ((Q ∘ₗ P) x) = (Q ∘ₗ P) x) ∧
    (∀ x, ‖(Q ∘ₗ P) x‖ ≤ 5 * L * ‖x‖) ∧
    LinearMap.range (Q ∘ₗ P) = H.map Q := by
  refine ⟨?_, ?_, range_comp_eq H P Q hPH hPid⟩
  · intro x
    simp only [LinearMap.comp_apply]
    rw [hPid _ (hQH _ (hPH x)), hQQ _ (hPH x)]
  · intro x
    obtain ⟨w, hw, hwn, hxw⟩ := hlift x
    have hker : Submodule.span ℝ (Set.range z) ≤ LinearMap.ker (Q ∘ₗ P) := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact LinearMap.mem_ker.mpr (hQz j)
    have h0 : Q (P w) = 0 := LinearMap.mem_ker.mp (hker hw)
    have hx : x = w + (x - w) := by abel
    have hPx : P x = P w + (x - w) := by
      calc P x = P (w + (x - w)) := by rw [← hx]
        _ = P w + (x - w) := by rw [map_add, hPid _ hxw]
    have hT : (Q ∘ₗ P) x = Q (x - w) := by
      simp only [LinearMap.comp_apply]
      rw [hPx, map_add, h0, zero_add]
    have h4 := mul_le_mul_of_nonneg_left hwn hL
    calc ‖(Q ∘ₗ P) x‖ = ‖Q (x - w)‖ := by rw [hT]
      _ ≤ L * ‖x - w‖ := hQnorm _ hxw
      _ ≤ L * (‖x‖ + ‖w‖) := mul_le_mul_of_nonneg_left (norm_sub_le _ _) hL
      _ ≤ 5 * L * ‖x‖ := by nlinarith [norm_nonneg x]

-- Scope: codimension formula/bound for range(QP) when ker Q ∩ H = span {P z_j}, E finite dim.
theorem complement_codim [FiniteDimensional ℝ E] (H : Submodule ℝ E) (P Q : E →ₗ[ℝ] E)
    {m : ℕ} (z : Fin m → E)
    (hPH : ∀ x, P x ∈ H) (hPid : ∀ h ∈ H, P h = h)
    (hker : LinearMap.ker Q ⊓ H = Submodule.span ℝ (Set.range (fun j => P (z j)))) :
    Module.finrank ℝ (LinearMap.range (Q ∘ₗ P)) +
        Module.finrank ℝ (Submodule.span ℝ (Set.range (fun j => P (z j))))
      = Module.finrank ℝ H ∧
    Module.finrank ℝ E - Module.finrank ℝ (LinearMap.range (Q ∘ₗ P))
      ≤ (Module.finrank ℝ E - Module.finrank ℝ H) + m := by
  have hrange := range_comp_eq H P Q hPH hPid
  have h1 := LinearMap.finrank_range_add_finrank_ker (Q.domRestrict H)
  have hr : LinearMap.range (Q.domRestrict H) = H.map Q := by
    show LinearMap.range (Q ∘ₗ H.subtype) = _
    rw [LinearMap.range_comp, Submodule.range_subtype]
  have hk : (LinearMap.ker (Q.domRestrict H)).map H.subtype = LinearMap.ker Q ⊓ H := by
    show (LinearMap.ker (Q ∘ₗ H.subtype)).map H.subtype = _
    rw [LinearMap.ker_comp, Submodule.map_comap_subtype, inf_comm]
  have hk2 : Module.finrank ℝ (LinearMap.ker (Q.domRestrict H))
      = Module.finrank ℝ (LinearMap.ker Q ⊓ H : Submodule ℝ E) := by
    rw [← hk]
    exact LinearEquiv.finrank_eq
      (Submodule.equivMapOfInjective _ (by intro a b hab; exact Subtype.ext hab) _)
  rw [hr, hk2, hker] at h1
  have hfirst : Module.finrank ℝ (LinearMap.range (Q ∘ₗ P)) +
        Module.finrank ℝ (Submodule.span ℝ (Set.range (fun j => P (z j))))
      = Module.finrank ℝ H := by
    rw [hrange]; exact h1
  refine ⟨hfirst, ?_⟩
  have hle : Module.finrank ℝ (Submodule.span ℝ (Set.range (fun j => P (z j))))
      ≤ Fintype.card (Fin m) := finrank_range_le_card (R := ℝ) (fun j => P (z j))
  rw [Fintype.card_fin] at hle
  have hH := Submodule.finrank_le H
  omega

end JLProjection

#print axioms JLProjection.complement_projection
#print axioms JLProjection.complement_codim
