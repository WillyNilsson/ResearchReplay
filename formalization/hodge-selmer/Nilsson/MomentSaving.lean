module

public import Nilsson.MomentScale
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Consequence of BSSbound with an explicit exponent

Set ε = η/40 and D = X^η. Absolute values n of leading coefficients
are bounded by C X. For the three exceptional regions of Proposition
tail this gives the saving η/20 in the sum of normalized orbit bounds.
-/

@[expose] public section
noncomputable section

namespace Nilsson.Moment
open Finset

def savingConstant (C η : ℝ) :=
  (1-scaleRatio)⁻¹ * (8 * eulerBound * C^(η/40 + 1/4))

theorem savingConstant_pos {C : ℝ} (hC : 1 ≤ C) (η : ℝ) :
    0 < savingConstant C η := by
  have hc : 0 < C := by linarith
  have hd := sub_pos.mpr scaleRatio_lt
  have he := euler_pos
  unfold savingConstant
  positivity

theorem budget_eq {X C : ℝ} (hX : 0 < X) (hC : 0 < C) (ε : ℝ) :
    budget X (C*X) ε = 8 * eulerBound * C^(ε + 1/4) * X^(5 + 2*ε) := by
  have he : X^(5 + 2*ε) = X^(19/4 : ℝ)*X^ε*X^ε*X^(1/4 : ℝ) := by
    rw [← Real.rpow_add hX, ← Real.rpow_add hX, ← Real.rpow_add hX]
    congr 1
    ring
  rw [budget, Real.mul_rpow (mul_pos hC hX).le hX.le, Real.mul_rpow hC.le hX.le,
    Real.mul_rpow hC.le hX.le, Real.rpow_add hC, he]
  ring

/-- Explicit power saving at any η > 0. J and the coefficient sets S j may
be arbitrary finite sets satisfying the three-region support condition. -/
theorem dyadic_saving {X C η : ℝ} (hX : 1 ≤ X) (hC : 1 ≤ C) (hη : 0 < η)
    (J : Finset ℕ) (S : ℕ → Finset ℕ)
    (hS : ∀ j ∈ J, ∀ n ∈ S j, 0 < n ∧ (n : ℝ) ≤ C*X ∧ Exceptional X (X^η) (2^j) n) :
    (∑ j ∈ J, ∑ n ∈ S j, orbitBound X (2^j) (η/40) n / (2^j)^2) ≤
      savingConstant C η * X^(5-η/20) := by
  have hx : 0 < X := by linarith
  have hc : 0 < C := by linarith
  have hd := Real.one_le_rpow hX hη.le
  have h := dyadic_bound hx (le_mul_of_one_le_left hx.le hC) hd
    (by positivity : 0 ≤ η / 40) J S hS
  rw [budget_eq hx hc] at h
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < (X^η)^(1/10 : ℝ))).mp
  refine h.trans (le_of_eq ?_)
  have he : X^(5 + 2*(η/40)) = (X^η)^(1/10 : ℝ) * X^(5-η/20) := by
    rw [← Real.rpow_mul hx.le, ← Real.rpow_add hx]
    congr 1
    ring
  rw [he, savingConstant]
  ring


/-- For fixed scale and |a|, encode the translates of each pair by orbit labels.
Any constant for the two signs or the choice of majorant is included in B. -/
def OrbitWitness {Ω : Type*} (P : Finset Ω) (X B η : ℝ) (j n : ℕ) : Prop :=
  ∃ b : ℕ, (b : ℝ) ≤ B * orbitBound X (2^j) (η/40) n ∧
    Nonempty ((↥P × Fin ((2^j)^2)) ↪ Fin b)

theorem OrbitWitness.bound {Ω : Type*} {P : Finset Ω} {X B η : ℝ} {j n : ℕ}
    (h : OrbitWitness P X B η j n) :
    (P.card : ℝ) ≤ B * (orbitBound X (2^j) (η/40) n / (2^j)^2) := by
  obtain ⟨b,hb,⟨e⟩⟩ := h
  have hc := Fintype.card_le_of_injective e e.injective
  simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin] at hc
  rw [← mul_div_assoc]
  apply (le_div_iff₀ (by positivity)).mpr
  exact le_trans (by exact_mod_cast hc) hb

/-- Power saving for an arbitrary finite collection of pairs, given a distinct
translate-orbit encoding and the local BSS bound in each occupied bin only. -/
theorem orbit_saving {X C B η : ℝ} (hX : 1 ≤ X) (hC : 1 ≤ C) (hB : 0 ≤ B)
    (hη : 0 < η) {Ω : Type*} (P : Finset Ω) (j n : Ω → ℕ)
    (hP : ∀ x ∈ P, 0 < n x ∧ (n x : ℝ) ≤ C*X ∧ Exceptional X (X^η) (2^j x) (n x))
    (hW : ∀ a b, (∃ x ∈ P, j x = a ∧ n x = b) →
      OrbitWitness (P.filter (fun x => j x = a ∧ n x = b)) X B η a b) :
    (P.card : ℝ) ≤ B * (savingConstant C η * X^(5-η/20)) := by
  let J := P.image j
  let T (a : ℕ) := P.filter (fun x => j x = a)
  let S (a : ℕ) := (T a).image n
  have occ (a b : ℕ) (hb : b ∈ S a) : ∃ x ∈ P, j x = a ∧ n x = b := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
    exact ⟨x,(mem_filter.mp hx).1,(mem_filter.mp hx).2,rfl⟩
  have hS (a : ℕ) (_ : a ∈ J) (b : ℕ) (hb : b ∈ S a) :
      0 < b ∧ (b : ℝ) ≤ C*X ∧ Exceptional X (X^η) (2^a) b := by
    obtain ⟨x,hx,rfl,rfl⟩ := occ a b hb
    exact hP x hx
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (dyadic_saving hX hC hη J S hS) hB)
  rw [card_eq_sum_card_fiberwise (s := P) (t := J) (f := j) (fun _ => mem_image_of_mem _),
    Nat.cast_sum, mul_sum]
  apply sum_le_sum
  intro a _
  change ((T a).card : ℝ) ≤ _
  rw [card_eq_sum_card_fiberwise (s := T a) (t := S a) (f := n) (fun _ => mem_image_of_mem _),
    Nat.cast_sum, mul_sum]
  apply sum_le_sum
  intro b hb
  rw [show (T a).filter (fun x => n x = b) =
    P.filter (fun x => j x = a ∧ n x = b) from filter_filter ..]
  exact (hW a b (occ a b hb)).bound

end Nilsson.Moment
end
