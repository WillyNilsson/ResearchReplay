import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Rat.Floor
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace WallCrossings

/-- Upper crossings for a positive slope `m`: `h ∈ [0,m)` with `(1-a+h)/m ≤ q`
(weak inequality). -/
def upperCount (a q : ℚ) (m : ℕ) : ℕ :=
  ((Finset.range m).filter (fun h : ℕ => 1 - a + h ≤ m * q)).card

/-- Lower crossings for slope `-m`: `h ∈ [0,m)` with `(a+h)/m < q`
(strict inequality). -/
def lowerCount (a q : ℚ) (m : ℕ) : ℕ :=
  ((Finset.range m).filter (fun h : ℕ => a + h < m * q)).card

/-- Individual floor, positive slope: `⌊a + m q⌋ = #{U ≤ q}`. -/
theorem floor_upper (a q : ℚ) (m : ℕ) (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hq0 : 0 < q) (hq1 : q < 1) (hm : 0 < m) :
    ⌊a + m * q⌋ = (upperCount a q m : ℤ) := by
  have hmpos : (0:ℚ) < m := by exact_mod_cast hm
  have hmq : (m:ℚ) * q < m := by nlinarith
  have hmq0 : 0 ≤ (m:ℚ) * q := by nlinarith
  have h0 : 0 ≤ ⌊a + m * q⌋ := Int.floor_nonneg.mpr (by linarith)
  have h1 : ⌊a + m * q⌋ < (m:ℤ) + 1 := by
    rw [Int.floor_lt]; push_cast; linarith
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le h0
  have hset : (Finset.range m).filter (fun h : ℕ => 1 - a + h ≤ m * q)
      = Finset.range k := by
    ext h
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨_, hh⟩
      have : ((h:ℤ) + 1 : ℤ) ≤ ⌊a + m * q⌋ := by
        rw [Int.le_floor]; push_cast; linarith
      omega
    · intro hh
      refine ⟨by omega, ?_⟩
      have : ((h:ℤ) + 1 : ℤ) ≤ ⌊a + m * q⌋ := by omega
      rw [Int.le_floor] at this; push_cast at this; linarith
  rw [upperCount, hset, Finset.card_range, hk]

/-- Individual floor, negative slope: `-⌊a - m q⌋ = #{L < q}`. -/
theorem floor_lower (a q : ℚ) (m : ℕ) (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hq0 : 0 < q) (hq1 : q < 1) (hm : 0 < m) :
    -⌊a - m * q⌋ = (lowerCount a q m : ℤ) := by
  have hmpos : (0:ℚ) < m := by exact_mod_cast hm
  have hmq : (m:ℚ) * q < m := by nlinarith
  have hmq0 : 0 ≤ (m:ℚ) * q := by nlinarith
  have h0 : ⌊a - m * q⌋ < 1 := by
    rw [Int.floor_lt]; push_cast; linarith
  have h1 : -(m:ℤ) ≤ ⌊a - m * q⌋ := by
    rw [Int.le_floor]; push_cast; linarith
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -⌊a - m * q⌋ by omega)
  have hset : (Finset.range m).filter (fun h : ℕ => a + h < m * q)
      = Finset.range k := by
    ext h
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨_, hh⟩
      have : ⌊a - m * q⌋ < -(h:ℤ) := by
        rw [Int.floor_lt]; push_cast; linarith
      omega
    · intro hh
      refine ⟨by omega, ?_⟩
      have : ⌊a - m * q⌋ < -(h:ℤ) := by omega
      rw [Int.floor_lt] at this; push_cast at this; linarith
  rw [lowerCount, hset, Finset.card_range, hk]

/-- Per-term floor for an arbitrary integer slope (zero allowed). -/
theorem floor_term (a q : ℚ) (n : ℤ) (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hq0 : 0 < q) (hq1 : q < 1) :
    (⌊a + n * q⌋ : ℚ) =
      (if 0 < n then (upperCount a q n.natAbs : ℚ) else 0)
        - (if n < 0 then (lowerCount a q n.natAbs : ℚ) else 0) := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = n.natAbs := ⟨_, rfl⟩
  rw [← hm]
  rcases lt_trichotomy n 0 with h | h | h
  · have h2 := Int.natAbs_of_nonneg (show 0 ≤ -n by omega)
    rw [Int.natAbs_neg, ← hm] at h2
    have hmpos : 0 < m := by omega
    have hnq : (n:ℚ) = -((m:ℕ):ℚ) := by
      have h3 : n = -((m:ℕ):ℤ) := by omega
      exact_mod_cast h3
    rw [if_neg (by omega), if_pos h, hnq,
      show a + -((m:ℕ):ℚ) * q = a - (m:ℕ) * q by ring]
    have hl := floor_lower a q m ha0 ha1 hq0 hq1 hmpos
    have h4 : ⌊a - (m:ℕ) * q⌋ = -((lowerCount a q m : ℕ) : ℤ) := by omega
    have h5 : (⌊a - (m:ℕ) * q⌋ : ℚ) = -((lowerCount a q m : ℕ) : ℚ) := by
      exact_mod_cast h4
    rw [h5]; ring
  · subst h
    have : ⌊a⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨ha0, ha1⟩
    simp [this]
  · have h2 := Int.natAbs_of_nonneg h.le
    rw [← hm] at h2
    have hmpos : 0 < m := by omega
    have hnq : (n:ℚ) = ((m:ℕ):ℚ) := by exact_mod_cast h2.symm
    rw [if_pos h, if_neg (by omega), hnq]
    have hu := floor_upper a q m ha0 ha1 hq0 hq1 hmpos
    rw [hu]; simp

/-- Crossing-count identity (3): for finitely many slopes `n j` (zero allowed)
with zero total and `a j ∈ [0,1)`, `0 < q < 1`:
`(∑ fract(a j + n j q)) - 1 = (∑ a j - 1) + ∑_{n<0} #{L < q} - ∑_{n>0} #{U ≤ q}`. -/
theorem crossing_sum {ι : Type*} (s : Finset ι) (a : ι → ℚ) (n : ι → ℤ) (q : ℚ)
    (ha0 : ∀ j ∈ s, 0 ≤ a j) (ha1 : ∀ j ∈ s, a j < 1)
    (hq0 : 0 < q) (hq1 : q < 1) (hsum : ∑ j ∈ s, n j = 0) :
    (∑ j ∈ s, Int.fract (a j + n j * q)) - 1
      = ((∑ j ∈ s, a j) - 1)
        + (∑ j ∈ s.filter (fun j => n j < 0), (lowerCount (a j) q (n j).natAbs : ℚ))
        - (∑ j ∈ s.filter (fun j => 0 < n j), (upperCount (a j) q (n j).natAbs : ℚ)) := by
  have key : ∀ j ∈ s, Int.fract (a j + n j * q) =
      a j + n j * q - ((if 0 < n j then (upperCount (a j) q (n j).natAbs : ℚ) else 0)
        - (if n j < 0 then (lowerCount (a j) q (n j).natAbs : ℚ) else 0)) := by
    intro j hj
    rw [← floor_term (a j) q (n j) (ha0 j hj) (ha1 j hj) hq0 hq1]
    rfl
  have hn : (∑ j ∈ s, (n j : ℚ)) = 0 := by
    rw [← Int.cast_sum, hsum]; simp
  rw [Finset.sum_congr rfl key, Finset.sum_filter, Finset.sum_filter]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hn]
  ring

/-- Equality test (weak): upper entry `(1-0+0)/2 = 1/2 = q` is counted. -/
example : upperCount 0 (1/2) 2 = 1 := by
  have h := floor_upper 0 (1/2) 2 (le_refl 0) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h2 : ⌊(0:ℚ) + ((2:ℕ):ℚ) * (1/2)⌋ = 1 := by
    rw [Int.floor_eq_iff]; norm_num
  rw [h2] at h
  omega

/-- Equality test (strict): lower entry `(0+1)/2 = 1/2 = q` is not counted. -/
example : lowerCount 0 (1/2) 2 = 1 := by
  have h := floor_lower 0 (1/2) 2 (le_refl 0) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h2 : ⌊(0:ℚ) - ((2:ℕ):ℚ) * (1/2)⌋ = -1 := by
    rw [Int.floor_eq_iff]; norm_num
  rw [h2] at h
  omega

#print axioms WallCrossings.floor_upper
#print axioms WallCrossings.floor_lower
#print axioms WallCrossings.crossing_sum

end WallCrossings
