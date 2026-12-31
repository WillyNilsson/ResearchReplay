module

public import Nilsson.MomentBox
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Size of the cusp code

The d³ labels for the ternary residues cancel against the three
remaining first-row widths. The minor quotient and five final widths
supply q⁻⁶. All dependence on u and v cancels.
-/

@[expose] public section
noncomputable section

namespace Nilsson.Moment

private theorem cells_nat_card {T : ℝ} (hT : 1 ≤ T) :
    (Nat.card ↥(cells T) : ℝ) ≤ 5*T := by
  rw [Nat.card_eq_fintype_card,Fintype.card_coe]
  exact cells_bound hT

private theorem prepend {T : ℝ} {Y : Type*} (hT : 1 ≤ T)
    {b : ℝ} (hb : (Nat.card Y : ℝ) ≤ b) :
    (Nat.card (↥(cells T) × Y) : ℝ) ≤ 5*T*b := by
  rw [Nat.card_prod,Nat.cast_mul]
  have h := zero_le_one.trans hT
  exact mul_le_mul (cells_nat_card hT) hb (by positivity) (by positivity)

variable {H u v ε : ℝ} {q d : ℕ}

theorem Slice.window_size (s : Slice H u v q d) :
    (Nat.card (Windows H u v q d) : ℝ) ≤
      2 * 5^9 * H^10 / ((d : ℝ)^3 * (q : ℝ)^6) := by
  have hw := s.widths
  have hq := s.toCusp.q_real
  have hd := s.d_real
  have hu := s.toCusp.u_pos
  have hv := s.toCusp.v_pos
  have h := prepend hw.w01 (prepend hw.wM (prepend hw.w02 (prepend hw.w03
    (prepend hw.w12 (prepend hw.w13 (prepend hw.w22 (prepend hw.w23
      (cells_nat_card hw.w33))))))))
  refine h.trans (le_of_eq ?_)
  field_simp

def sliceCost (ε H : ℝ) (q : ℕ) :=
  4 * (5 : ℝ)^9 * divisorConstant ε * (H^2)^ε * H^10 / (q : ℝ)^6

theorem sliceCost_nonneg (hε : 0 < ε) (H : ℝ) (q : ℕ) : 0 ≤ sliceCost ε H q := by
  have hd := divisorConstant_pos hε
  unfold sliceCost
  positivity

theorem Slice.code_size (hε : 0 < ε) (s : Slice H u v q d) :
    (Nat.card (CuspCode ε H u v q d) : ℝ) ≤ sliceCost ε H q := by
  have hc := divisorConstant_pos hε
  have hq := s.toCusp.q_real
  have hd := s.d_real
  have hH := s.toCusp.h_pos
  have he : Nat.card (Labels d (Fin 3)) = d^3 := by
    rw [label_count s.d_sqfree,Fintype.card_fin]
  have hw : (divisorSlots ε H : ℝ) ≤ divisorConstant ε * (H^2)^ε :=
    Nat.floor_le (by positivity)
  have hg := mul_le_mul_of_nonneg_left s.window_size
    (by positivity : 0 ≤ (d : ℝ)^3)
  have h₂ := mul_le_mul_of_nonneg_left hw (by norm_num : (0 : ℝ) ≤ 2)
  rw [CuspCode, Nat.card_prod, Nat.card_prod, Nat.card_prod, he,
    Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, Nat.card_fin]
  push_cast
  refine le_trans (mul_le_mul h₂ hg (by positivity) (by positivity)) (le_of_eq ?_)
  unfold sliceCost
  field_simp
  ring

end Nilsson.Moment
end
