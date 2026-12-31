import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Floor
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# WallQuartic

Exact rational floor checks for the quartic pencil (Section 6 and Section 7
of the manuscript). For a phase `x = {t+q}` with `0 < x < 1` and `x`
away from the quarters, the moving dimensions are

* `D_A = ⌊4x⌋`,
* `D_B = ⌊4·{1/2 + ε x}⌋`,
* `D_C = ⌊2·{-2x}⌋` for `ε = +1` and `D_C = ⌊2·{-x}⌋` for `ε = -1`.

We prove that at least one of them vanishes, for either orientation. We also
prove the exterior statement (`D_C⁻ > 0` forces `D_A ≤ 1`), the vanishing of
the phase sum of the `p+1` row, the substitution `x ↦ {1/2 + ε x}`, and
the floor formula for the moving dimension `⌊p x⌋`.

The identification of moving dimensions with these floors is the manuscript's
background (cohomological) input. It is not formalized here. Only the
arithmetic statements are proved.
-/

namespace WallQuartic

/-- First moving dimension `D_A = ⌊4x⌋`. -/
def DA (x : ℚ) : ℤ := ⌊4 * x⌋

/-- Second moving dimension in orientation `ε`: `⌊4·{1/2 + ε x}⌋`. -/
def DB (ε x : ℚ) : ℤ := ⌊4 * Int.fract (1 / 2 + ε * x)⌋

/-- Third moving dimension, positive orientation: `⌊2·{-2x}⌋`. -/
def DCpos (x : ℚ) : ℤ := ⌊2 * Int.fract (-2 * x)⌋

/-- Third moving dimension, negative orientation: `⌊2·{-x}⌋`. -/
def DCneg (x : ℚ) : ℤ := ⌊2 * Int.fract (-x)⌋

lemma fract_of (a : ℚ) (k : ℤ) (h1 : (k : ℚ) ≤ a) (h2 : a < k + 1) :
    Int.fract a = a - k := by
  have h : ⌊a⌋ = k := Int.floor_eq_iff.mpr ⟨h1, h2⟩
  rw [← Int.self_sub_floor, h]

lemma floor_eq_zero_of (a : ℚ) (h1 : 0 ≤ a) (h2 : a < 1) : ⌊a⌋ = 0 :=
  Int.floor_eq_zero_iff.mpr ⟨h1, h2⟩

-- Scope: positive orientation, every 0<x<1 away from quarters; some dimension vanishes.
theorem positive_cover (x : ℚ) (h0 : 0 < x) (h1 : x < 1)
    (hq1 : x ≠ 1 / 4) (hq2 : x ≠ 1 / 2) (hq3 : x ≠ 3 / 4) :
    DA x = 0 ∨ DB 1 x = 0 ∨ DCpos x = 0 := by
  rcases lt_or_gt_of_ne hq1 with h | h
  · left
    unfold DA
    exact floor_eq_zero_of _ (by linarith) (by linarith)
  · rcases lt_or_gt_of_ne hq2 with h' | h'
    · right; right
      unfold DCpos
      rw [fract_of (-2 * x) (-1) (by push_cast; linarith) (by push_cast; linarith)]
      apply floor_eq_zero_of
      · push_cast; linarith
      · push_cast; linarith
    · rcases lt_or_gt_of_ne hq3 with h'' | h''
      · right; left
        unfold DB
        rw [fract_of (1 / 2 + 1 * x) 1 (by push_cast; linarith) (by push_cast; linarith)]
        apply floor_eq_zero_of
        · push_cast; linarith
        · push_cast; linarith
      · right; right
        unfold DCpos
        rw [fract_of (-2 * x) (-2) (by push_cast; linarith) (by push_cast; linarith)]
        apply floor_eq_zero_of
        · push_cast; linarith
        · push_cast; linarith

-- Scope: negative orientation, every 0<x<1 away from quarters; some dimension vanishes.
theorem negative_cover (x : ℚ) (h0 : 0 < x) (h1 : x < 1)
    (hq1 : x ≠ 1 / 4) (hq2 : x ≠ 1 / 2) :
    DA x = 0 ∨ DB (-1) x = 0 ∨ DCneg x = 0 := by
  rcases lt_or_gt_of_ne hq1 with h | h
  · left
    unfold DA
    exact floor_eq_zero_of _ (by linarith) (by linarith)
  · rcases lt_or_gt_of_ne hq2 with h' | h'
    · right; left
      unfold DB
      rw [fract_of (1 / 2 + -1 * x) 0 (by push_cast; linarith) (by push_cast; linarith)]
      apply floor_eq_zero_of
      · push_cast; linarith
      · push_cast; linarith
    · right; right
      unfold DCneg
      rw [fract_of (-x) (-1) (by push_cast; linarith) (by push_cast; linarith)]
      apply floor_eq_zero_of
      · push_cast; linarith
      · push_cast; linarith

-- Scope: both orientations together (the two-orientation test).
theorem both_orientations (x : ℚ) (h0 : 0 < x) (h1 : x < 1)
    (hq1 : x ≠ 1 / 4) (hq2 : x ≠ 1 / 2) (hq3 : x ≠ 3 / 4) :
    (DA x = 0 ∨ DB 1 x = 0 ∨ DCpos x = 0) ∧
    (DA x = 0 ∨ DB (-1) x = 0 ∨ DCneg x = 0) :=
  ⟨positive_cover x h0 h1 hq1 hq2 hq3, negative_cover x h0 h1 hq1 hq2⟩

-- Scope: exterior repetition; for 0<x<1, x ≠ 1/2, D_C⁻ > 0 forces D_A ≤ 1.
-- (At x = 1/2 the statement is false, so genericity is needed.)
theorem exterior (x : ℚ) (_h0 : 0 < x) (h1 : x < 1) (hq2 : x ≠ 1 / 2)
    (hC : 0 < DCneg x) : DA x ≤ 1 := by
  rcases lt_or_gt_of_ne hq2 with h | h
  · unfold DA
    have : ⌊4 * x⌋ < 2 := Int.floor_lt.mpr (by push_cast; linarith)
    omega
  · exfalso
    have hz : DCneg x = 0 := by
      unfold DCneg
      rw [fract_of (-x) (-1) (by push_cast; linarith) (by push_cast; linarith)]
      apply floor_eq_zero_of
      · push_cast; linarith
      · push_cast; linarith
    omega

/-- The row with `p` copies of `t` followed by `-p t`. -/
def row (p : ℕ) (t : ℚ) : Fin (p + 1) → ℚ :=
  fun i => if (i : ℕ) < p then t else -((p : ℚ) * t)

-- Scope: the phase sum of the p+1 row vanishes (slopes: take t = 1).
theorem row_sum (p : ℕ) (t : ℚ) : ∑ i : Fin (p + 1), row p t i = 0 := by
  have h1 : ∀ i : Fin p, row p t i.castSucc = t := fun i => by
    simp [row, i.isLt]
  have h2 : row p t (Fin.last p) = -((p : ℚ) * t) := by
    simp [row]
  rw [Fin.sum_univ_castSucc, Finset.sum_congr rfl (fun i _ => h1 i), h2]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

-- Scope: the substitution t ↦ 1/2 + ε t replaces x = {y} by {1/2 + ε x}.
theorem subst (ε : ℤ) (y : ℚ) :
    Int.fract (1 / 2 + ε * Int.fract y) = Int.fract (1 / 2 + ε * y) := by
  refine Int.fract_eq_fract.mpr ⟨-(ε * ⌊y⌋), ?_⟩
  have hy : Int.fract y = y - ⌊y⌋ := (Int.self_sub_floor y).symm
  rw [hy]
  push_cast
  ring

-- Scope: floor formula; for 0<x<1 the moving dimension ⌊p x⌋ equals
-- the number of j < p with j+1 ≤ p x.
theorem floor_count (p : ℕ) (x : ℚ) (h0 : 0 < x) (h1 : x < 1) :
    ⌊(p : ℚ) * x⌋ =
      (((Finset.range p).filter (fun j : ℕ => ((j : ℚ) + 1) ≤ p * x)).card : ℤ) := by
  have hnn : 0 ≤ (p : ℚ) * x := mul_nonneg (Nat.cast_nonneg p) h0.le
  have hpx : (p : ℚ) * x ≤ p := by
    have := mul_le_mul_of_nonneg_left h1.le (Nat.cast_nonneg (α := ℚ) p)
    linarith
  obtain ⟨n, hn⟩ : ∃ n, n = ⌊(p : ℚ) * x⌋₊ := ⟨_, rfl⟩
  have hnle : (n : ℚ) ≤ p * x := by rw [hn]; exact Nat.floor_le hnn
  have hlt : (p : ℚ) * x < n + 1 := by rw [hn]; exact Nat.lt_floor_add_one _
  have hfl : ⌊(p : ℚ) * x⌋ = (n : ℤ) :=
    Int.floor_eq_iff.mpr ⟨by push_cast; exact hnle, by push_cast; exact hlt⟩
  have hnp : n ≤ p := by
    have : (n : ℚ) ≤ p := le_trans hnle hpx
    exact_mod_cast this
  have hfilt : (Finset.range p).filter (fun j : ℕ => ((j : ℚ) + 1) ≤ p * x)
      = Finset.range n := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨_, hj⟩
      have hj' : j + 1 ≤ ⌊(p : ℚ) * x⌋₊ := Nat.le_floor (by push_cast; exact hj)
      rw [← hn] at hj'
      omega
    · intro hj
      refine ⟨by omega, ?_⟩
      have h3 : ((j + 1 : ℕ) : ℚ) ≤ n := by exact_mod_cast (show j + 1 ≤ n by omega)
      push_cast at h3
      linarith
  rw [hfl, hfilt, Finset.card_range]

end WallQuartic

#print axioms WallQuartic.positive_cover
#print axioms WallQuartic.negative_cover
#print axioms WallQuartic.both_orientations
#print axioms WallQuartic.exterior
#print axioms WallQuartic.row_sum
#print axioms WallQuartic.subst
#print axioms WallQuartic.floor_count
