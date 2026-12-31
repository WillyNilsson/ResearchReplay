module

public import Nilsson.MomentDivisor
public import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Integer boxes and signed divisors for the cusp count

A quotient and residue identify an integer. In a box |a| ≤ L the
quotient by d takes at most 5L/d values provided L ≥ d. A signed
divisor is identified by its sign and its index in the positive
divisors of the known product.
-/

@[expose] public section
noncomputable section

namespace Nilsson.Moment
open Finset

def cells (T : ℝ) : Finset ℤ := Icc (-(⌊2*T⌋₊ : ℤ)) (⌊2*T⌋₊ : ℤ)

/-- A convenient common bound for both exact multiples and arbitrary residues. -/
theorem cells_bound {T : ℝ} (hT : 1 ≤ T) : ((cells T).card : ℝ) ≤ 5*T := by
  rw [cells,Int.card_Icc]
  have he (m : ℕ) : ((m : ℤ)+1 - (-m)).toNat = m+1+m := by omega
  rw [he]
  push_cast
  linarith [Nat.floor_le (by linarith : 0 ≤ 2*T)]

theorem quotient_mem {T : ℝ} (hT : 1 ≤ T) {n : ℕ} (hn : 0 < n) {a : ℤ}
    (ha : |(a : ℝ)| ≤ T*n) : a / (n : ℤ) ∈ cells T := by
  have hn' : 0 < (n : ℤ) := by exact_mod_cast hn
  have h₀ := Int.emod_nonneg a hn'.ne'
  have hu := Int.emod_lt_of_pos a hn'
  have hb : |((a%(n : ℤ) : ℤ) : ℝ)| ≤ (n : ℝ) := by
    exact_mod_cast (show |a%(n : ℤ)| ≤ n by rw [abs_of_nonneg h₀]; exact hu.le)
  have he : (((a/(n : ℤ) : ℤ) : ℝ)) * (n : ℝ) = a - ((a%(n : ℤ) : ℤ) : ℝ) := by
    exact_mod_cast (show a/(n : ℤ)*n = a - a%(n : ℤ) by
      rw [mul_comm]; linarith only [Int.emod_add_mul_ediv a (n : ℤ)])
  have H : |((a/(n : ℤ) : ℤ) : ℝ)| ≤ 2*T := by
    apply (mul_le_mul_iff_left₀ (by positivity : 0 < (n : ℝ))).mp
    rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), ← abs_mul, he]
    rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
    have hk := le_mul_of_one_le_left (Nat.cast_nonneg (α := ℝ) n) hT
    linarith only [abs_sub (a : ℝ) ((a%(n : ℤ) : ℤ) : ℝ),ha,hb,hk]
  have hw : (a/(n : ℤ)).natAbs ≤ ⌊2*T⌋₊ := Nat.le_floor (by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    exact H)
  rw [cells,mem_Icc]
  omega

theorem recover_quotient {a b d : ℤ} (h : d ∣ a-b) (he : a/d = b/d) : a = b := by
  have hm : b%d = a%d := Int.modEq_iff_dvd.mpr h
  have ha := Int.emod_add_mul_ediv a d
  rw [he, ← hm, Int.emod_add_mul_ediv] at ha
  exact ha.symm

def indexOfDivisor (m a : ℕ) := (m.divisors.filter (· < a)).card

theorem divisor_index_lt {m a : ℕ} (ha : a ∈ m.divisors) :
    indexOfDivisor m a < m.divisors.card := by
  apply card_lt_card
  refine ⟨filter_subset .., ?_⟩
  intro h
  exact lt_irrefl _ (mem_filter.mp (h ha)).2

theorem divisor_index_mono {m a b : ℕ} (ha : a ∈ m.divisors) (hab : a < b) :
    indexOfDivisor m a < indexOfDivisor m b := by
  apply card_lt_card
  constructor
  · intro x hx
    obtain ⟨hx,h⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx,h.trans hab⟩
  intro h
  exact lt_irrefl _ (mem_filter.mp (h (mem_filter.mpr ⟨ha,hab⟩))).2

theorem divisor_recover {m a b : ℤ} (hm : m ≠ 0) (ha : a ∣ m) (hb : b ∣ m)
    (hs : decide (a < 0) = decide (b < 0))
    (he : indexOfDivisor m.natAbs a.natAbs = indexOfDivisor m.natAbs b.natAbs) :
    a = b := by
  have hd : a.natAbs = b.natAbs := by
    have mem {x : ℤ} (h : x ∣ m) : x.natAbs ∈ m.natAbs.divisors :=
      Nat.mem_divisors.mpr ⟨Int.natAbs_dvd_natAbs.mpr h, Int.natAbs_ne_zero.mpr hm⟩
    exact le_antisymm (le_of_not_gt fun h => (divisor_index_mono (mem hb) h).ne he.symm)
      (le_of_not_gt fun h => (divisor_index_mono (mem ha) h).ne he)
  simp only [decide_eq_decide] at hs
  omega

def divisorSlots (ε H : ℝ) := ⌊divisorConstant ε * (H^2)^ε⌋₊

theorem divisor_fits {ε H : ℝ} (hε : 0 < ε) {m a : ℤ} (hm : m ≠ 0) (ha : a ∣ m)
    (hH : |(m : ℝ)| ≤ H^2) :
    indexOfDivisor m.natAbs a.natAbs < divisorSlots ε H := by
  have hn := Int.natAbs_ne_zero.mpr hm
  have h : a.natAbs ∈ m.natAbs.divisors := Nat.mem_divisors.mpr ⟨Int.natAbs_dvd_natAbs.mpr ha,hn⟩
  refine (divisor_index_lt h).trans_le (Nat.le_floor ?_)
  refine (divisor_bound hε hn).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) ?_ hε.le) (divisorConstant_pos hε).le)
  rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  exact hH

end Nilsson.Moment
end
