module

public import Nilsson.MomentCorner
public import Nilsson.MomentResidue
public import Nilsson.MomentCells
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The ten-coordinate cusp box

The entries have the weights of the two-factor reduction. For each
fixed first divisor d the nine required quotient widths are at least
one. The diagonal pair is controlled by a signed divisor instead.
-/

@[expose] public section
noncomputable section

namespace Nilsson.Moment

/-- Conditions on the box in the deep cusp. H is the enlarged height. -/
structure Cusp (H u v : ℝ) (q : ℕ) : Prop where
  sqfree : Squarefree q
  upper : (q : ℝ) ≤ H
  order : v ≤ u
  lower : 1 ≤ v
  deep : H < q*u

/-- The nonzero minor is supplied by the trace argument in the field case. -/
structure Member (H u v : ℝ) (q : ℕ) (B : Mat) : Prop where
  symmetric : ∀ i j, B i j = B j i
  special : Block q B
  minor : corner B ≠ 0
  box : CornerBox B H u v
  a02 : |(B 0 2 : ℝ)| * v ≤ H
  a03 : |(B 0 3 : ℝ)| ≤ H
  a12 : |(B 1 2 : ℝ)| ≤ H
  a13 : |(B 1 3 : ℝ)| ≤ H*v
  a22 : |(B 2 2 : ℝ)| * v ≤ H*u
  a23 : |(B 2 3 : ℝ)| ≤ H*u
  a33 : |(B 3 3 : ℝ)| ≤ H*u*v

structure Slice (H u v : ℝ) (q d : ℕ) : Prop extends Cusp H u v q where
  divides : d ∣ q
  firstSize : (d : ℝ) * u * v ≤ H
  minorSize : (q : ℝ) * u^2 ≤ 2 * H^2

variable {H u v : ℝ} {q d : ℕ} {B : Mat}

theorem Cusp.q_pos (h : Cusp H u v q) : 0 < q := Nat.pos_of_ne_zero h.sqfree.ne_zero
theorem Cusp.v_pos (h : Cusp H u v q) : 0 < v := lt_of_lt_of_le zero_lt_one h.lower
theorem Cusp.u_one (h : Cusp H u v q) : 1 ≤ u := h.lower.trans h.order
theorem Cusp.u_pos (h : Cusp H u v q) : 0 < u := h.v_pos.trans_le h.order
theorem Cusp.q_real (h : Cusp H u v q) : 0 < (q : ℝ) := by exact_mod_cast h.q_pos
theorem Cusp.h_pos (h : Cusp H u v q) : 0 < H := h.q_real.trans_le h.upper

theorem Member.congr (m : Member H u v q B) : Congruences q B := m.special 0

theorem Member.slice (m : Member H u v q B) (h : Cusp H u v q) :
    Slice H u v q (firstDivisor q B) := by
  refine ⟨h, Nat.gcd_dvd_left _ _, ?_, m.congr.scale_bound m.minor h.u_pos m.box⟩
  exact (m.congr.row_bound h.sqfree m.minor h.u_pos h.v_pos m.box h.deep).2.1

theorem Member.diagonal (m : Member H u v q B) (h : Cusp H u v q) :
    B 0 0 * B 1 1 ≠ 0 :=
  (m.congr.row_bound h.sqfree m.minor h.u_pos h.v_pos m.box h.deep).1

theorem Member.diagonal_size (m : Member H u v q B) (h : Cusp H u v q) :
    |((B 0 0 * B 1 1 : ℤ) : ℝ)| * u^2 ≤ H^2 := by
  rw [Int.cast_mul, abs_mul]
  have hu := h.u_pos
  calc
    _ = |(B 0 0 : ℝ)| * u * (|(B 1 1 : ℝ)| * u) := by ring
    _ ≤ |(B 0 0 : ℝ)| * u * (H*v) := mul_le_mul_of_nonneg_left m.box.second (by positivity)
    _ = (|(B 0 0 : ℝ)| * u * v) * H := by ring
    _ ≤ _ := by rw [sq]; exact mul_le_mul_of_nonneg_right m.box.first m.box.size

theorem Member.minor_size (m : Member H u v q B) (h : Cusp H u v q) :
    |(corner B : ℝ)| * u^2 ≤ 2*H^2 := by
  have hu := h.u_pos
  rw [corner, Int.cast_sub, Int.cast_pow]
  refine le_trans (mul_le_mul_of_nonneg_right (abs_sub _ _) (sq_nonneg u)) ?_
  rw [add_mul, abs_pow, ← mul_pow, two_mul]
  exact add_le_add (pow_le_pow_left₀ (by positivity) m.box.off 2) (m.diagonal_size h)

theorem Slice.d_pos (s : Slice H u v q d) : 0 < d :=
  Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero s.sqfree.ne_zero s.divides)

theorem Slice.d_real (s : Slice H u v q d) : 0 < (d : ℝ) := by exact_mod_cast s.d_pos

theorem Slice.d_sqfree (s : Slice H u v q d) : Squarefree d :=
  fun x hx => s.sqfree x (dvd_trans hx s.divides)

/-- The effective lengths after dividing by d or q. The order is
01, minor, 02, 03, 12, 13, 22, 23, 33 (indices from zero). -/
structure Widths (H u v q d : ℝ) : Prop where
  w01 : 1 ≤ H/(u*d)
  wM : 1 ≤ 2*H^2/(u^2*q)
  w02 : 1 ≤ H/(v*d)
  w03 : 1 ≤ H/d
  w12 : 1 ≤ H/q
  w13 : 1 ≤ H*v/q
  w22 : 1 ≤ H*u/(v*q)
  w23 : 1 ≤ H*u/q
  w33 : 1 ≤ H*u*v/q

theorem Slice.widths (s : Slice H u v q d) : Widths H u v q d := by
  have hq := s.toCusp.q_real
  have hd := s.d_real
  have hu := s.toCusp.u_pos
  have hv := s.toCusp.v_pos
  have hH := s.toCusp.h_pos
  have h₁ : u*d ≤ H := by
    rw [mul_comm]
    exact (le_mul_of_one_le_right (by positivity) s.lower).trans s.firstSize
  have h₂ : v*d ≤ H := (mul_le_mul_of_nonneg_right s.order hd.le).trans h₁
  have h₃ : (q : ℝ) ≤ H*u := s.upper.trans (le_mul_of_one_le_right hH.le s.toCusp.u_one)
  constructor <;> apply (one_le_div (by positivity)).mpr
  · exact h₁
  · rw [mul_comm]; exact s.minorSize
  · exact h₂
  · exact (le_mul_of_one_le_left hd.le s.lower).trans h₂
  · exact s.upper
  · exact s.upper.trans (le_mul_of_one_le_right hH.le s.lower)
  · rw [mul_comm]
    exact mul_le_mul s.upper s.order hv.le hH.le
  · exact h₃
  · exact h₃.trans (le_mul_of_one_le_right (by positivity) s.lower)


abbrev Windows (H u v q d : ℝ) :=
  ↥(cells (H/(u*d))) × ↥(cells (2*H^2/(u^2*q))) ×
  ↥(cells (H/(v*d))) × ↥(cells (H/d)) ×
  ↥(cells (H/q)) × ↥(cells (H*v/q)) ×
  ↥(cells (H*u/(v*q))) × ↥(cells (H*u/q)) × ↥(cells (H*u*v/q))

abbrev CuspCode (ε H u v : ℝ) (q d : ℕ) :=
  (Bool × Fin (divisorSlots ε H)) × Labels d (Fin 3) × Windows H u v q d

theorem scale_quotient {a : ℤ} {s L : ℝ} (hs : 0 < s) {d : ℕ} (hd : 0 < d)
    (h : |(a : ℝ)| * s ≤ L) : |(a : ℝ)| ≤ L/(s*d)*d := by
  rw [← div_div, div_mul_cancel₀ _ (by positivity)]
  exact (le_div_iff₀ hs).mpr h

theorem base_quotient {a : ℤ} {L : ℝ} {d : ℕ} (hd : 0 < d)
    (h : |(a : ℝ)| ≤ L) : |(a : ℝ)| ≤ L/d*d := by
  rw [div_mul_cancel₀ _ (by positivity)]
  exact h

def ternary (B : Mat) (i j : Fin 3) := B i.succ j.succ

def encode {ε : ℝ} (hε : 0 < ε) (s : Slice H u v q d) (B : Mat) (m : Member H u v q B) :
    CuspCode ε H u v q d := by
  have hw := s.widths
  have h := s.toCusp
  have hx : |((B 0 0 * B 1 1 : ℤ) : ℝ)| ≤ H^2 :=
    (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ h.u_one)).trans (m.diagonal_size h)
  exact ⟨⟨decide (B 0 0 < 0),⟨indexOfDivisor (B 0 0 * B 1 1).natAbs (B 0 0).natAbs,
      divisor_fits hε (m.diagonal h) (dvd_mul_right _ _) hx⟩⟩,
    label d (ternary B),
    ⟨_,quotient_mem hw.w01 s.d_pos (scale_quotient h.u_pos s.d_pos m.box.off)⟩,
    ⟨_,quotient_mem hw.wM h.q_pos (scale_quotient (pow_pos h.u_pos _) h.q_pos (m.minor_size h))⟩,
    ⟨_,quotient_mem hw.w02 s.d_pos (scale_quotient h.v_pos s.d_pos m.a02)⟩,
    ⟨_,quotient_mem hw.w03 s.d_pos (base_quotient s.d_pos m.a03)⟩,
    ⟨_,quotient_mem hw.w12 h.q_pos (base_quotient h.q_pos m.a12)⟩,
    ⟨_,quotient_mem hw.w13 h.q_pos (base_quotient h.q_pos m.a13)⟩,
    ⟨_,quotient_mem hw.w22 h.q_pos (scale_quotient h.v_pos h.q_pos m.a22)⟩,
    ⟨_,quotient_mem hw.w23 h.q_pos (base_quotient h.q_pos m.a23)⟩,
    ⟨_,quotient_mem hw.w33 h.q_pos (base_quotient h.q_pos m.a33)⟩⟩

end Nilsson.Moment
end
