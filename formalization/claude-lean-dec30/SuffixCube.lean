import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Module SuffixCube: the neighboring-jump estimate `4 V ≤ J²` (equation (4) of the manuscript).

Setting: integer paths `x y : ℕ → ℤ` on indices `0..n`.
* `x n = 0` and `|x (i+1) - x i| = 1` for `i < n`;
* `|y (i+1) - y i| = 1` for `i < n`;
* for `i ≤ n`: `y i = x i - 1`, or (`x i ≤ 0` and `y i = 1 - x i`).
Flips are the indices `i ≤ n` with `x i ≤ 0 < y i`; jump heights are `a i = 1 - x i`.
-/

namespace SuffixCube

open Finset

/-- The set of flips: old value nonpositive, new value positive. -/
def flips (n : ℕ) (x y : ℕ → ℤ) : Finset ℕ :=
  (Finset.range (n + 1)).filter (fun i => x i ≤ 0 ∧ 0 < y i)

theorem mem_flips (n : ℕ) (x y : ℕ → ℤ) (j : ℕ) :
    j ∈ flips n x y ↔ j ≤ n ∧ x j ≤ 0 ∧ 0 < y j := by
  unfold flips
  rw [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]

/-- On a flip the new value is `1 - x i`, i.e. the jump height. -/
theorem flip_new_value (n : ℕ) (x y : ℕ → ℤ)
    (hy : ∀ i ≤ n, y i = x i - 1 ∨ (x i ≤ 0 ∧ y i = 1 - x i))
    (i : ℕ) (hi : i ∈ flips n x y) : y i = 1 - x i := by
  obtain ⟨hin, hx, hyi⟩ := (mem_flips n x y i).mp hi
  have := hy i hin
  omega

/-- Adjacent nonpositive old values: both flip or neither does. -/
theorem adj (n : ℕ) (x y : ℕ → ℤ)
    (hys : ∀ i < n, |y (i+1) - y i| = 1)
    (hy : ∀ i ≤ n, y i = x i - 1 ∨ (x i ≤ 0 ∧ y i = 1 - x i))
    (i : ℕ) (hi : i < n) (h0 : x i ≤ 0) (h1 : x (i+1) ≤ 0) :
    0 < y i ↔ 0 < y (i+1) := by
  have hs := (abs_eq (by norm_num : (0:ℤ) ≤ 1)).mp (hys i hi)
  have ha := hy i (by omega)
  have hb := hy (i+1) (by omega)
  constructor <;> intro h <;> omega

/-- Walk to the right from a flip: every value between `x j` and `0` is attained on a flip. -/
theorem walk (n : ℕ) (x y : ℕ → ℤ) (hend : x n = 0)
    (hxs : ∀ i < n, |x (i+1) - x i| = 1)
    (hys : ∀ i < n, |y (i+1) - y i| = 1)
    (hy : ∀ i ≤ n, y i = x i - 1 ∨ (x i ≤ 0 ∧ y i = 1 - x i)) :
    ∀ m j, n - j = m → j ∈ flips n x y → ∀ v, x j ≤ v → v ≤ 0 →
      ∃ k ∈ flips n x y, x k = v := by
  intro m
  induction m with
  | zero =>
    intro j hm hj v h1 h2
    obtain ⟨hjn, _, _⟩ := (mem_flips n x y j).mp hj
    have hjeq : j = n := by omega
    have hx : x j = 0 := by rw [hjeq]; exact hend
    exact ⟨j, hj, by omega⟩
  | succ m ih =>
    intro j hm hj v h1 h2
    obtain ⟨hjn, hxj, hyj⟩ := (mem_flips n x y j).mp hj
    by_cases hv : v = x j
    · exact ⟨j, hj, hv.symm⟩
    · have hxlt : x j < 0 := by omega
      have hjlt : j < n := by
        rcases Nat.lt_or_ge j n with h | h
        · exact h
        · exfalso
          have : j = n := by omega
          rw [this, hend] at hxlt
          exact lt_irrefl _ hxlt
      have hs' := (abs_eq (by norm_num : (0:ℤ) ≤ 1)).mp (hxs j hjlt)
      have hx1 : x (j+1) ≤ v := by omega
      have hx1' : x (j+1) ≤ 0 := by omega
      have hyj1 : 0 < y (j+1) := (adj n x y hys hy j hjlt hxj hx1').mp hyj
      have hj1 : j + 1 ∈ flips n x y :=
        (mem_flips n x y (j+1)).mpr ⟨by omega, hx1', hyj1⟩
      exact ih (j+1) (by omega) hj1 v hx1 h2

/-- Combinatorial key (stronger than the max-version): for any flip of height `A = 1 - x i`,
every height `1..A` occurs among the flips. In particular this holds for a maximal jump. -/
theorem heights_present (n : ℕ) (x y : ℕ → ℤ) (hend : x n = 0)
    (hxs : ∀ i < n, |x (i+1) - x i| = 1)
    (hys : ∀ i < n, |y (i+1) - y i| = 1)
    (hy : ∀ i ≤ n, y i = x i - 1 ∨ (x i ≤ 0 ∧ y i = 1 - x i)) :
    ∀ i ∈ flips n x y, ∀ h : ℤ, 1 ≤ h → h ≤ 1 - x i →
      ∃ j ∈ flips n x y, 1 - x j = h := by
  intro i hi h h1 h2
  obtain ⟨k, hk, hkv⟩ :=
    walk n x y hend hxs hys hy (n - i) i rfl hi (1 - h) (by omega) (by omega)
  exact ⟨k, hk, by omega⟩

/-- Generic inequality: positive heights closed downward give `∑ a³ ≤ (∑ a)²`,
plus the auxiliary bound `a_i (a_i + 1) ≤ 2 ∑ a`. -/
theorem cube_le_sq_aux {ι : Type*} [DecidableEq ι] (a : ι → ℤ) :
    ∀ n : ℕ, ∀ F : Finset ι, F.card = n → (∀ i ∈ F, 1 ≤ a i) →
      (∀ i ∈ F, ∀ h : ℤ, 1 ≤ h → h ≤ a i → ∃ j ∈ F, a j = h) →
      (∑ i ∈ F, a i ^ 3 ≤ (∑ i ∈ F, a i) ^ 2) ∧
        (∀ i ∈ F, a i * (a i + 1) ≤ 2 * ∑ i ∈ F, a i) := by
  intro n
  induction n with
  | zero =>
    intro F hF _ _
    rw [Finset.card_eq_zero] at hF
    subst hF
    simp
  | succ n ih =>
    intro F hF hpos hP
    have hne : F.Nonempty := by
      rw [← Finset.card_pos, hF]; exact Nat.succ_pos n
    obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image F a hne
    have hcard : (F.erase i).card = n := by
      rw [Finset.card_erase_of_mem hi, hF]; omega
    have hpos' : ∀ j ∈ F.erase i, 1 ≤ a j :=
      fun j hj => hpos j (Finset.mem_of_mem_erase hj)
    have hP' : ∀ j ∈ F.erase i, ∀ h : ℤ, 1 ≤ h → h ≤ a j → ∃ k ∈ F.erase i, a k = h := by
      intro j hj h h1 h2
      obtain ⟨k, hk, hkh⟩ := hP j (Finset.mem_of_mem_erase hj) h h1 h2
      by_cases hki : k = i
      · refine ⟨j, hj, ?_⟩
        rw [hki] at hkh
        have := hmax j (Finset.mem_of_mem_erase hj)
        linarith
      · exact ⟨k, Finset.mem_erase.mpr ⟨hki, hk⟩, hkh⟩
    obtain ⟨ihc, ihl⟩ := ih (F.erase i) hcard hpos' hP'
    have hsum : ∑ j ∈ F, a j = a i + ∑ j ∈ F.erase i, a j :=
      (Finset.add_sum_erase F a hi).symm
    have hsum3 : ∑ j ∈ F, a j ^ 3 = a i ^ 3 + ∑ j ∈ F.erase i, a j ^ 3 :=
      (Finset.add_sum_erase F (fun j => a j ^ 3) hi).symm
    have hs0 : 0 ≤ ∑ j ∈ F.erase i, a j :=
      Finset.sum_nonneg (fun j hj => by have := hpos' j hj; linarith)
    have hA : 1 ≤ a i := hpos i hi
    have key : a i * (a i - 1) ≤ 2 * ∑ j ∈ F.erase i, a j := by
      by_cases h1 : a i = 1
      · rw [h1]; linarith
      · obtain ⟨k, hk, hkv⟩ := hP i hi (a i - 1) (by omega) (by linarith)
        have hki : k ≠ i := by
          intro h; rw [h] at hkv; linarith
        have hk' := ihl k (Finset.mem_erase.mpr ⟨hki, hk⟩)
        rw [hkv] at hk'
        have e : (a i - 1) * (a i - 1 + 1) = a i * (a i - 1) := by ring
        linarith
    constructor
    · rw [hsum, hsum3]
      have h := mul_le_mul_of_nonneg_left key (by linarith : (0:ℤ) ≤ a i)
      have e1 : a i * (a i * (a i - 1)) = a i ^ 3 - a i ^ 2 := by ring
      have e2 : a i * (2 * ∑ j ∈ F.erase i, a j) = 2 * (a i * ∑ j ∈ F.erase i, a j) := by ring
      have e3 : (a i + ∑ j ∈ F.erase i, a j) ^ 2
          = a i ^ 2 + 2 * (a i * ∑ j ∈ F.erase i, a j) + (∑ j ∈ F.erase i, a j) ^ 2 := by ring
      rw [e3]
      rw [e1, e2] at h
      linarith
    · intro j hj
      rw [hsum]
      have hj1 := hmax j hj
      have hj0 := hpos j hj
      have hm : a j * (a j + 1) ≤ a i * (a i + 1) :=
        mul_le_mul hj1 (by linarith) (by linarith) (by linarith)
      have e : a i * (a i + 1) = a i * (a i - 1) + 2 * a i := by ring
      linarith

/-- Scope: equation (4) of the manuscript, `4 V ≤ J²` with `V = ∑_{flips} a_i³`,
`J = 2 ∑_{flips} a_i`, `a_i = 1 - x_i`, under the path hypotheses above
(the empty flip set is included). Proved from scratch, no "no skipped heights" assumption. -/
theorem neighbor_jump_cubic (n : ℕ) (x y : ℕ → ℤ) (hend : x n = 0)
    (hxs : ∀ i < n, |x (i+1) - x i| = 1)
    (hys : ∀ i < n, |y (i+1) - y i| = 1)
    (hy : ∀ i ≤ n, y i = x i - 1 ∨ (x i ≤ 0 ∧ y i = 1 - x i)) :
    4 * ∑ i ∈ flips n x y, (1 - x i) ^ 3 ≤ (2 * ∑ i ∈ flips n x y, (1 - x i)) ^ 2 := by
  have hpos : ∀ i ∈ flips n x y, 1 ≤ 1 - x i := by
    intro i hi
    obtain ⟨_, hx, _⟩ := (mem_flips n x y i).mp hi
    linarith
  obtain ⟨h1, -⟩ := cube_le_sq_aux (fun i => 1 - x i) _ (flips n x y) rfl hpos
    (heights_present n x y hend hxs hys hy)
  have h2 : ∑ i ∈ flips n x y, (1 - x i) ^ 3 ≤ (∑ i ∈ flips n x y, (1 - x i)) ^ 2 := h1
  have e : (2 * ∑ i ∈ flips n x y, (1 - x i)) ^ 2 = 4 * (∑ i ∈ flips n x y, (1 - x i)) ^ 2 := by
    ring
  rw [e]
  linarith

end SuffixCube

-- Scope: combinatorial key (every height 1..A appears among flips below a flip of height A).
#print axioms SuffixCube.heights_present
-- Scope: the generic cubic bound ∑ a³ ≤ (∑ a)² for downward-closed positive heights.
#print axioms SuffixCube.cube_le_sq_aux
-- Scope: the neighboring-jump estimate 4V ≤ J² (manuscript equation (4)).
#print axioms SuffixCube.neighbor_jump_cubic
