module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Why the full-size unbalanced factor needs no determinant test

When the original representation is the standard plus its dual,
identify the ambient reciprocal group with the group on the first
summand. The circle maps onto the determinant torus, so the presence
of the special linear subgroup already gives the full group.
-/

@[expose] public section
noncomputable section
namespace Nilsson.FourSharp

open Finset Matrix

variable {K L : Type*} [Field K] [IsAlgClosed K] [Group L]

theorem root_unit (z : Kˣ) {n : ℕ} (h : 0 < n) :
    ∃ t : Kˣ, t ^ n = z := by
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (z:K) h
  have hn : x ≠ 0 := by
    intro he
    rw [he,zero_pow h.ne'] at hx
    exact z.ne_zero hx.symm
  exact ⟨Units.mk0 x hn,Units.ext (by rw [Units.val_pow_eq_pow_val]; exact hx)⟩

omit [IsAlgClosed K] in
theorem circle_determinant (p q : ℕ) (h : q ≤ p) (z : Kˣ) :
    (diagonal (Sum.elim (fun _ : Fin p => (z:K)) (fun _ : Fin q => (↑(z⁻¹):K)))).det =
      ((z^(p-q) : Kˣ) : K) := by
  rw [det_diagonal,Fintype.prod_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr,prod_const,card_univ,Fintype.card_fin]
  rw [← Units.val_pow_eq_pow_val,← Units.val_pow_eq_pow_val,
    ← Units.val_mul,inv_pow,← pow_sub z h]

/-- Contains all reciprocal scalars, and in fact every element of
the ambient group L. Only the circle matrices and containment of
the determinant kernel are required. -/
theorem full_group (det : L →* Kˣ) (H : Subgroup L)
    (derived : det.ker ≤ H) (p q : ℕ) (h : q < p)
    (circle : ∀ z : Kˣ, ∃ t ∈ H,
      (det t:K) = (diagonal (Sum.elim (fun _ : Fin p => (z:K))
        (fun _ : Fin q => (↑(z⁻¹):K)))).det) : H = ⊤ := by
  apply eq_top_iff.mpr
  intro g _
  obtain ⟨z,hz⟩ := root_unit (det g) (show 0 < p-q by omega)
  obtain ⟨t,ht,he⟩ := circle z
  rw [circle_determinant p q h.le z,hz] at he
  have hh : g*t⁻¹ ∈ det.ker := by
    rw [MonoidHom.mem_ker,map_mul,map_inv,Units.ext he,mul_inv_cancel]
  simpa using H.mul_mem (derived hh) ht

end Nilsson.FourSharp

#print axioms Nilsson.FourSharp.circle_determinant
#print axioms Nilsson.FourSharp.full_group
