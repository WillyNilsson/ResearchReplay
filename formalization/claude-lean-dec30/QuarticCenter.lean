import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# QuarticCenter

Finite-product centering lemma (Section 14 of the manuscript).

Setting: a finite index type `ι` (possibly empty, i.e. zero coordinates),
finite nonempty coordinate types `α i`, integer-valued one-variable
functions `g i : α i → ℤ` (possibly constant), and an integer offset `c`.
Fixed parity in each coordinate means `2 ∣ g i a - g i b` for all `a b`.

`hi`/`lo` are the max/min of `g i`, `mid = (hi + lo)/2` (exact integer),
`rad = (hi - lo)/2 ≥ 0`. The adjusted offset is `c + ∑ mid`.
We prove that the maximum over all choices `u` of `|c + ∑ g i (u i)|` is
`|c + ∑ mid| + ∑ rad`, attained by an explicit choice, and that the centered
values `g i a - mid i` have absolute value at most `rad i` and parity `rad i`.
-/

noncomputable section

namespace QuarticCenter

open Finset

variable {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, Fintype (α i)]
  [∀ i, Nonempty (α i)]

/-- Maximum of the `i`-th function. -/
def hi (g : ∀ i, α i → ℤ) (i : ι) : ℤ :=
  (univ : Finset (α i)).sup' univ_nonempty (g i)

/-- Minimum of the `i`-th function. -/
def lo (g : ∀ i, α i → ℤ) (i : ι) : ℤ :=
  (univ : Finset (α i)).inf' univ_nonempty (g i)

/-- A point where the maximum is attained. -/
def argmax (g : ∀ i, α i → ℤ) (i : ι) : α i :=
  Classical.choose
    (exists_mem_eq_sup' (univ_nonempty : (univ : Finset (α i)).Nonempty) (g i))

/-- A point where the minimum is attained. -/
def argmin (g : ∀ i, α i → ℤ) (i : ι) : α i :=
  Classical.choose
    (exists_mem_eq_inf' (univ_nonempty : (univ : Finset (α i)).Nonempty) (g i))

/-- Integer midpoint of the range. -/
def mid (g : ∀ i, α i → ℤ) (i : ι) : ℤ := (hi g i + lo g i) / 2

/-- Radius of the range. -/
def rad (g : ∀ i, α i → ℤ) (i : ι) : ℤ := (hi g i - lo g i) / 2

omit [Fintype ι] in
lemma hi_eq (g : ∀ i, α i → ℤ) (i : ι) : hi g i = g i (argmax g i) :=
  (Classical.choose_spec
    (exists_mem_eq_sup' (univ_nonempty : (univ : Finset (α i)).Nonempty) (g i))).2

omit [Fintype ι] in
lemma lo_eq (g : ∀ i, α i → ℤ) (i : ι) : lo g i = g i (argmin g i) :=
  (Classical.choose_spec
    (exists_mem_eq_inf' (univ_nonempty : (univ : Finset (α i)).Nonempty) (g i))).2

omit [Fintype ι] in
lemma le_hi (g : ∀ i, α i → ℤ) (i : ι) (a : α i) : g i a ≤ hi g i :=
  le_sup' (g i) (mem_univ a)

omit [Fintype ι] in
lemma lo_le (g : ∀ i, α i → ℤ) (i : ι) (a : α i) : lo g i ≤ g i a :=
  inf'_le (g i) (mem_univ a)

/-- The explicit extremal choice. -/
def attain (g : ∀ i, α i → ℤ) (c : ℤ) : ∀ i, α i := fun i =>
  if 0 ≤ c + ∑ j, mid g j then argmax g i else argmin g i

section parity

variable (g : ∀ i, α i → ℤ) (hpar : ∀ i (a b : α i), (2 : ℤ) ∣ g i a - g i b)
include hpar

omit [Fintype ι] in
lemma two_dvd_hi_sub_lo (i : ι) : (2 : ℤ) ∣ hi g i - lo g i := by
  rw [hi_eq, lo_eq]; exact hpar _ _ _

omit [Fintype ι] in
lemma mid_two (i : ι) : mid g i * 2 = hi g i + lo g i := by
  unfold mid
  apply Int.ediv_mul_cancel
  have h := two_dvd_hi_sub_lo g hpar i
  have e : hi g i + lo g i = (hi g i - lo g i) + 2 * lo g i := by ring
  rw [e]
  exact dvd_add h (dvd_mul_right 2 _)

omit [Fintype ι] in
lemma rad_two (i : ι) : rad g i * 2 = hi g i - lo g i := by
  unfold rad
  exact Int.ediv_mul_cancel (two_dvd_hi_sub_lo g hpar i)

omit [Fintype ι] in
lemma mid_add_rad (i : ι) : mid g i + rad g i = hi g i := by
  have h1 := mid_two g hpar i
  have h2 := rad_two g hpar i
  linarith

omit [Fintype ι] in
lemma mid_sub_rad (i : ι) : mid g i - rad g i = lo g i := by
  have h1 := mid_two g hpar i
  have h2 := rad_two g hpar i
  linarith

omit [Fintype ι] in
lemma rad_nonneg (i : ι) : 0 ≤ rad g i := by
  have h1 := rad_two g hpar i
  have h2 := lo_le g i (argmax g i)
  have h3 := hi_eq g i
  linarith

omit [Fintype ι] in
/-- Centered values lie in `[-rad, rad]`. -/
lemma centered_abs_le (i : ι) (a : α i) : |g i a - mid g i| ≤ rad g i := by
  have h1 := mid_add_rad g hpar i
  have h2 := mid_sub_rad g hpar i
  have h3 := le_hi g i a
  have h4 := lo_le g i a
  exact abs_le.mpr ⟨by linarith, by linarith⟩

omit [Fintype ι] in
/-- Centered values have the parity of the radius. -/
lemma centered_parity (i : ι) (a : α i) :
    (2 : ℤ) ∣ (g i a - mid g i) - rad g i := by
  have h1 := mid_add_rad g hpar i
  have h2 := hi_eq g i
  have e : (g i a - mid g i) - rad g i = g i a - g i (argmax g i) := by linarith
  rw [e]
  exact hpar _ _ _

-- Scope: full centering lemma. The maximum over all choices `u` of
-- `|c + ∑ i, g i (u i)|` equals `|c + ∑ mid| + ∑ rad` (upper bound for every
-- `u`, and equality at the explicit choice `attain`); centered values have
-- absolute value ≤ rad and parity rad.  Empty `ι` and constant `g i` allowed.
theorem centering (c : ℤ) :
    (∀ u : (∀ i, α i),
        |c + ∑ i, g i (u i)| ≤ |c + ∑ i, mid g i| + ∑ i, rad g i) ∧
    |c + ∑ i, g i (attain g c i)| = |c + ∑ i, mid g i| + ∑ i, rad g i ∧
    (∀ i (a : α i), |g i a - mid g i| ≤ rad g i ∧
        (2 : ℤ) ∣ (g i a - mid g i) - rad g i) ∧
    (∀ i, 0 ≤ rad g i) := by
  refine ⟨?_, ?_, fun i a => ⟨centered_abs_le g hpar i a, centered_parity g hpar i a⟩,
    rad_nonneg g hpar⟩
  · intro u
    have key : c + ∑ i, g i (u i)
        = (c + ∑ i, mid g i) + ∑ i, (g i (u i) - mid g i) := by
      rw [sum_sub_distrib]; ring
    have hS1 : ∑ i, (g i (u i) - mid g i) ≤ ∑ i, rad g i :=
      sum_le_sum (fun i _ => (abs_le.mp (centered_abs_le g hpar i (u i))).2)
    have hS2 : ∑ i, -rad g i ≤ ∑ i, (g i (u i) - mid g i) :=
      sum_le_sum (fun i _ => (abs_le.mp (centered_abs_le g hpar i (u i))).1)
    rw [sum_neg_distrib] at hS2
    rw [key]
    have hf1 := le_abs_self (c + ∑ i, mid g i)
    have hf2 := neg_abs_le (c + ∑ i, mid g i)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have hR : 0 ≤ ∑ i, rad g i := sum_nonneg (fun i _ => rad_nonneg g hpar i)
    by_cases hf : 0 ≤ c + ∑ j, mid g j
    · have hs : ∑ i, g i (attain g c i) = ∑ i, (mid g i + rad g i) :=
        sum_congr rfl (fun i _ => by
          rw [show attain g c i = argmax g i from if_pos hf, ← hi_eq g i,
            mid_add_rad g hpar i])
      rw [hs, sum_add_distrib, abs_of_nonneg hf,
        abs_of_nonneg (by linarith : (0:ℤ) ≤ c + (∑ i, mid g i + ∑ i, rad g i))]
      ring
    · have hf' : c + ∑ j, mid g j < 0 := not_le.mp hf
      have hs : ∑ i, g i (attain g c i) = ∑ i, (mid g i - rad g i) :=
        sum_congr rfl (fun i _ => by
          rw [show attain g c i = argmin g i from if_neg hf, ← lo_eq g i,
            mid_sub_rad g hpar i])
      rw [hs, sum_sub_distrib, abs_of_neg hf',
        abs_of_neg (by linarith : c + (∑ i, mid g i - ∑ i, rad g i) < 0)]
      ring

end parity

omit [Fintype ι] in
/-- Constant coordinates have radius zero. -/
lemma rad_eq_zero_of_const (g : ∀ i, α i → ℤ) (i : ι)
    (h : ∀ a b : α i, g i a = g i b) : rad g i = 0 := by
  unfold rad
  rw [hi_eq, lo_eq, h (argmax g i) (argmin g i)]
  simp

end QuarticCenter

end

#print axioms QuarticCenter.centering
