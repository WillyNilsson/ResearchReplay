module

public import Nilsson.MomentRecovery
public import Nilsson.MomentCapacity
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The complete fixed-box cusp lattice estimate

For squarefree q, 1 ≤ q ≤ H, u ≥ v ≥ 1 and H < q u, a symmetric
integral matrix in the ten-coordinate box with the indicated minors
divisible by q and nonzero binary minor has a code in a uniformly
bounded set. Sum over d | q and pay two subpower divisor losses.
-/

@[expose] public section
noncomputable section

namespace Nilsson.Moment
open Finset
open scoped Classical

variable {H u v ε : ℝ} {q d : ℕ}

theorem slice_bound (hε : 0 < ε) (h : Cusp H u v q) (P : Finset Mat)
    (hP : ∀ B ∈ P, Member H u v q B ∧ firstDivisor q B = d) :
    (P.card : ℝ) ≤ sliceCost ε H q := by
  rcases P.eq_empty_or_nonempty with h₀ | ⟨B,hB⟩
  · rw [h₀,card_empty,Nat.cast_zero]
    exact sliceCost_nonneg hε H q
  have s : Slice H u v q d := (hP B hB).2 ▸ (hP B hB).1.slice h
  let f : ↥P → CuspCode ε H u v q d := fun A => encode hε s A.val (hP _ A.property).1
  have hinj : Function.Injective f := by
    intro A B he
    exact Subtype.ext (encode_injective hε s (hP _ A.property).1 (hP _ B.property).1
      (hP _ A.property).2 (hP _ B.property).2 he)
  have hc := Nat.card_le_card_of_injective f hinj
  rw [Nat.card_eq_fintype_card, Fintype.card_coe] at hc
  exact le_trans (by exact_mod_cast hc) (s.code_size hε)

private theorem sum_slices (hε : 0 < ε) (h : Cusp H u v q) (P : Finset Mat)
    (hP : ∀ B ∈ P, Member H u v q B) :
    (P.card : ℝ) ≤ (q.divisors.card : ℝ) * sliceCost ε H q := by
  have hd (B : Mat) (_ : B ∈ P) : firstDivisor q B ∈ q.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _,h.sqfree.ne_zero⟩
  rw [card_eq_sum_card_fiberwise hd, Nat.cast_sum]
  calc
    _ ≤ ∑ _d ∈ q.divisors, sliceCost ε H q := by
      apply sum_le_sum
      intro d _
      refine slice_bound hε h (d := d) _ ?_
      intro B hB
      exact ⟨hP _ (mem_filter.mp hB).1,(mem_filter.mp hB).2⟩
    _ = _ := by rw [sum_const,nsmul_eq_mul]

def cuspConstant (ε : ℝ) := 4 * (5 : ℝ)^9 * divisorConstant (ε/3)^2

/-- Uniform in H,u,v,q and every finite family in the box. -/
theorem cusp_count (hε : 0 < ε) (h : Cusp H u v q) (P : Finset Mat)
    (hP : ∀ B ∈ P, Member H u v q B) :
    (P.card : ℝ) ≤ cuspConstant ε * H^(10+ε) / (q : ℝ)^6 := by
  have he : 0 < ε/3 := by positivity
  have hx := h.h_pos
  have hq := (divisor_bound he h.sqfree.ne_zero).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow h.q_real.le h.upper he.le)
      (divisorConstant_pos he).le)
  refine (sum_slices he h P hP).trans ((mul_le_mul_of_nonneg_right hq
    (sliceCost_nonneg he H q)).trans (le_of_eq ?_))
  have hr : H^(10+ε) = H^(ε/3) * (H^2)^(ε/3) * H^10 := by
    rw [← Real.rpow_natCast_mul hx.le, ← Real.rpow_add hx, ← Real.rpow_natCast,
      ← Real.rpow_add hx]
    congr 1
    push_cast
    ring
  rw [hr,cuspConstant,sliceCost]
  ring

end Nilsson.Moment
end
