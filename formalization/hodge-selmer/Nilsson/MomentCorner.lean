module

public import Nilsson.MomentCusp
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Congruences and size constraints for the integral cusp

Apply the trace calculation to an integral matrix. The size of the
minor bounds the cusp parameter. Squarefreeness gives divisibility of
the first row and uniqueness of the remaining entries modulo q/q'.
-/

@[expose] public section
noncomputable section

namespace Nilsson.Moment
open Module

abbrev Mat := Fin 4 → Fin 4 → ℤ

def corner (B : Mat) := B 0 1 ^ 2 - B 0 0 * B 1 1

/-- Only minors touching the first position are needed here. -/
def Congruences (q : ℕ) (B : Mat) : Prop :=
  ∀ i j : Fin 4, (q : ℤ) ∣ B 0 i * B 0 j - B 0 0 * B i j

def firstDivisor (q : ℕ) (B : Mat) := q.gcd (B 0 0).natAbs

theorem corner_nonzero {F : Type*} [Field F] [Algebra ℚ F]
    [FiniteDimensional ℚ F] [Algebra.IsSeparable ℚ F]
    (b : PowerBasis ℚ F) (hb : b.dim = 4) (α : F) (e : Basis (Fin 4) ℚ F)
    (he : Frame (α / slope b) e)
    (ha : ∀ (c : ℚ) (w : F), α ≠ algebraMap ℚ F c * w^2)
    (B : Mat) (hB : ∀ i j, (B i j : ℚ) = entry b α e i j) :
    corner B ≠ 0 := by
  intro h
  apply cusp_minor_ne_zero b hb α he ha
  rw [← hB,← hB,← hB]
  exact_mod_cast h

variable {q : ℕ} {B : Mat}

theorem Congruences.dvd_corner (h : Congruences q B) : (q : ℤ) ∣ corner B := by
  rw [corner,sq]
  exact h 1 1

theorem Congruences.first_row (h : Congruences q B) (hq : Squarefree q) (i : Fin 4) :
    (firstDivisor q B : ℤ) ∣ B 0 i := by
  have hd : firstDivisor q B ∣ q := Nat.gcd_dvd_left _ _
  have hs : Squarefree (firstDivisor q B) := fun x hx => hq x (dvd_trans hx hd)
  have hc : (firstDivisor q B : ℤ) ∣ B 0 0 := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
  apply ((Int.squarefree_natCast.mpr hs).dvd_pow_iff_dvd two_ne_zero).mp
  rw [sq]
  have H := dvd_add (dvd_trans (Int.ofNat_dvd.mpr hd) (h i i)) (dvd_mul_of_dvd_left hc (B i i))
  rwa [sub_add_cancel] at H

/-- The first row determines the entire matrix modulo q/q'. -/
theorem Congruences.completion (h : Congruences q B) (hq : Squarefree q)
    {A : Mat} (hA : Congruences q A) (hr : ∀ i, A 0 i = B 0 i) (i j : Fin 4) :
    ((q / firstDivisor q B : ℕ) : ℤ) ∣ A i j - B i j := by
  have H := dvd_sub (h i j) (hA i j)
  rw [hr i,hr j,hr 0,show
    B 0 i * B 0 j - B 0 0 * B i j - (B 0 i * B 0 j - B 0 0 * A i j) =
    B 0 0 * (A i j - B i j) by ring,Int.natCast_dvd,Int.natAbs_mul] at H
  rw [Int.natCast_dvd,firstDivisor]
  exact (Nat.coprime_div_gcd_of_squarefree hq).dvd_of_dvd_mul_left
    (dvd_trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)) H)

theorem divisor_size {n : ℕ} {a : ℤ} (ha : a ≠ 0) (h : (n : ℤ) ∣ a) :
    (n : ℝ) ≤ |(a : ℝ)| := by
  have H := Nat.le_of_dvd (Int.natAbs_pos.mpr ha) (Int.natCast_dvd.mp h)
  exact_mod_cast (show (n : ℤ) ≤ |a| by rw [← Int.natCast_natAbs]; exact_mod_cast H)

theorem Congruences.diagonal_nonzero (h : Congruences q B) (hq : Squarefree q)
    (hc : corner B ≠ 0) (h₁ : |(B 0 1 : ℝ)| < q) : B 0 0 * B 1 1 ≠ 0 := by
  intro he
  have hd := h.dvd_corner
  rw [corner,he,sub_zero] at hc hd
  have hn : B 0 1 ≠ 0 := fun h => hc (by rw [h]; simp)
  have hv := ((Int.squarefree_natCast.mpr hq).dvd_pow_iff_dvd two_ne_zero).mp hd
  exact h₁.not_ge (divisor_size hn hv)


/-- The box weights for the first three entries of the binary minor. -/
structure CornerBox (B : Mat) (H u v : ℝ) : Prop where
  size : 0 ≤ H
  first : |(B 0 0 : ℝ)| * u * v ≤ H
  off : |(B 0 1 : ℝ)| * u ≤ H
  second : |(B 1 1 : ℝ)| * u ≤ H * v

theorem Congruences.scale_bound (h : Congruences q B) (hc : corner B ≠ 0)
    {H u v : ℝ} (hu : 0 < u) (hbox : CornerBox B H u v) :
    (q : ℝ) * u^2 ≤ 2 * H^2 := by
  have hoff := pow_le_pow_left₀ (by positivity) hbox.off 2
  have hdiag : (|(B 0 0 : ℝ)| * |(B 1 1 : ℝ)|) * u^2 ≤ H^2 := by
    calc
      _ = |(B 0 0 : ℝ)| * u * (|(B 1 1 : ℝ)| * u) := by ring
      _ ≤ |(B 0 0 : ℝ)| * u * (H*v) := mul_le_mul_of_nonneg_left hbox.second (by positivity)
      _ = (|(B 0 0 : ℝ)| * u * v) * H := by ring
      _ ≤ _ := by rw [sq]; exact mul_le_mul_of_nonneg_right hbox.first hbox.size
  calc
    _ ≤ |(corner B : ℝ)| * u^2 :=
      mul_le_mul_of_nonneg_right (divisor_size hc h.dvd_corner) (sq_nonneg _)
    _ ≤ (|(B 0 1 : ℝ)^2| + |(B 0 0 : ℝ) * (B 1 1 : ℝ)|) * u^2 := by
      rw [corner,Int.cast_sub,Int.cast_pow,Int.cast_mul]
      exact mul_le_mul_of_nonneg_right (abs_sub _ _) (sq_nonneg _)
    _ ≤ _ := by
      rw [add_mul, abs_pow, abs_mul, ← mul_pow, two_mul]
      exact add_le_add hoff hdiag

/-- In the range H < qu, both diagonal entries are nonzero and the whole
first row is a multiple of q' with q'uv ≤ H. -/
theorem Congruences.row_bound (h : Congruences q B) (hq : Squarefree q)
    (hc : corner B ≠ 0) {H u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hbox : CornerBox B H u v) (hr : H < q*u) :
    B 0 0 * B 1 1 ≠ 0 ∧ (firstDivisor q B : ℝ) * u * v ≤ H ∧
      ∀ i, (firstDivisor q B : ℤ) ∣ B 0 i := by
  have h₁ := (mul_lt_mul_iff_left₀ hu).mp (hbox.off.trans_lt hr)
  have hn := h.diagonal_nonzero hq hc h₁
  refine ⟨hn, ?_, h.first_row hq⟩
  have hn' : B 0 0 ≠ 0 := left_ne_zero_of_mul hn
  have hd := divisor_size hn' (h.first_row hq 0)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd hu.le) hv.le).trans hbox.first

end Nilsson.Moment
end
