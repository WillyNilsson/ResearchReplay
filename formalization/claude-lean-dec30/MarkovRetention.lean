import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Flags-to-rank inequalities (deterministic part of `flagbound`)

Positions are integers, `x : ℤ → ℝ` are labels and `F : ℤ → Prop` marks flagged
positions.  The flagged positions are strictly increasing in `x`:
`F a → F b → a < b → x a < x b`.

Blocks: `L = [0,m)`, `J = [2m,3m)`, `R = [6m,7m)`, `S = -R = (-7m,-6m]`.
Averages `[g]_D` are normalized sums over the block.

Out of scope: the probabilistic estimate `∑ₘ E(U_m² + V_m²) ≤ C`, which in the
manuscript follows from `avsingle`.  We prove only the deterministic implications
of `flagbound`, plus `U_m, V_m ≥ 0`.
-/

namespace MarkovRetention

open Classical

noncomputable section

/-- The block `L = [0,m)`. -/
def Lb (m : ℤ) : Finset ℤ := Finset.Ico 0 m
/-- The block `J = [2m,3m)`. -/
def Jb (m : ℤ) : Finset ℤ := Finset.Ico (2 * m) (3 * m)
/-- The block `R = [6m,7m)`. -/
def Rb (m : ℤ) : Finset ℤ := Finset.Ico (6 * m) (7 * m)
/-- The block `S = -R`, written as an interval. -/
def Sb (m : ℤ) : Finset ℤ := Finset.Ioc (-(7 * m)) (-(6 * m))

/-- `S` is exactly the reflection of `R`. -/
theorem mem_Sb_iff (m j : ℤ) : j ∈ Sb m ↔ -j ∈ Rb m := by
  simp only [Sb, Rb, Finset.mem_Ioc, Finset.mem_Ico]
  omega

/-- Block average `[g]_D`. -/
def avg (D : Finset ℤ) (g : ℤ → ℝ) : ℝ := (∑ j ∈ D, g j) / (D.card : ℝ)

variable (x : ℤ → ℝ) (F : ℤ → Prop)

/-- Indicator of being flagged. -/
def flag (j : ℤ) : ℝ := if F j then 1 else 0

/-- `B_j(t)`: some flagged site within distance `t` of `j` has label `≤ x_j`. -/
def B (j t : ℤ) : ℝ := if ∃ k, F k ∧ |k - j| ≤ t ∧ x k ≤ x j then 1 else 0

/-- `C_j(t)`: some flagged site within distance `t` of `j` has label `> x_j`. -/
def C (j t : ℤ) : ℝ := if ∃ k, F k ∧ |k - j| ≤ t ∧ x j < x k then 1 else 0

/-- Indicator `1{x_j < x_i}`. -/
def below (i j : ℤ) : ℝ := if x j < x i then 1 else 0

theorem pt_L (hmono : ∀ a b : ℤ, F a → F b → a < b → x a < x b) {m i j : ℤ}
    (hi : i ∈ Jb m) (hFi : F i) (hj : j ∈ Lb m) :
    flag F j + (1 - B x F j (3 * m)) ≤ below x i j := by
  simp only [Jb, Lb, Finset.mem_Ico] at hi hj
  unfold flag B below
  by_cases hFj : F j
  · have hlt : x j < x i := hmono j i hFj hFi (by omega)
    have hex : ∃ k, F k ∧ |k - j| ≤ 3 * m ∧ x k ≤ x j :=
      ⟨j, hFj, by rw [sub_self, abs_zero]; omega, le_refl _⟩
    rw [if_pos hFj, if_pos hex, if_pos hlt] <;> norm_num
  · rw [if_neg hFj]
    by_cases hex : ∃ k, F k ∧ |k - j| ≤ 3 * m ∧ x k ≤ x j
    · rw [if_pos hex]
      split_ifs <;> norm_num
    · have hlt : x j < x i := by
        by_contra h
        exact hex ⟨i, hFi, abs_le.mpr ⟨by omega, by omega⟩, not_lt.mp h⟩
      rw [if_neg hex, if_pos hlt] <;> norm_num

theorem pt_R (hmono : ∀ a b : ℤ, F a → F b → a < b → x a < x b) {m i j : ℤ}
    (hi : i ∈ Jb m) (hFi : F i) (hj : j ∈ Rb m) :
    below x i j ≤ 1 - B x F j (3 * m) := by
  simp only [Jb, Rb, Finset.mem_Ico] at hi hj
  unfold below B
  by_cases hex : ∃ k, F k ∧ |k - j| ≤ 3 * m ∧ x k ≤ x j
  · rw [if_pos hex]
    obtain ⟨k, hFk, hk, hxk⟩ := hex
    have hk' := (abs_le.mp hk).1
    have hik : x i < x k := hmono i k hFi hFk (by omega)
    have hn : ¬ (x j < x i) := by intro h; linarith
    rw [if_neg hn] <;> norm_num
  · rw [if_neg hex]
    split_ifs <;> norm_num

theorem pt_C_left (hmono : ∀ a b : ℤ, F a → F b → a < b → x a < x b) {i j t : ℤ}
    (hFi : F i) (h : j + t < i) :
    C x F j t ≤ below x i j := by
  unfold C below
  by_cases hex : ∃ k, F k ∧ |k - j| ≤ t ∧ x j < x k
  · rw [if_pos hex]
    obtain ⟨k, hFk, hk, hxk⟩ := hex
    have hk' := (abs_le.mp hk).2
    have hki : x k < x i := hmono k i hFk hFi (by omega)
    have hlt : x j < x i := lt_trans hxk hki
    rw [if_pos hlt] <;> norm_num
  · rw [if_neg hex]
    split_ifs <;> norm_num

theorem pt_C_right {i j t : ℤ} (hFi : F i) (h : |i - j| ≤ t) :
    below x i j ≤ C x F j t := by
  unfold below C
  by_cases hlt : x j < x i
  · have hex : ∃ k, F k ∧ |k - j| ≤ t ∧ x j < x k := ⟨i, hFi, h, hlt⟩
    rw [if_pos hlt, if_pos hex] <;> norm_num
  · rw [if_neg hlt]
    split_ifs <;> norm_num

theorem C_mono {j t t' : ℤ} (h : t ≤ t') : C x F j t ≤ C x F j t' := by
  unfold C
  by_cases hex : ∃ k, F k ∧ |k - j| ≤ t ∧ x j < x k
  · have hex' : ∃ k, F k ∧ |k - j| ≤ t' ∧ x j < x k := by
      obtain ⟨k, hFk, hk, hxk⟩ := hex
      exact ⟨k, hFk, le_trans hk h, hxk⟩
    rw [if_pos hex, if_pos hex'] <;> norm_num
  · rw [if_neg hex]
    split_ifs <;> norm_num

theorem div_affine_le {a b d c : ℝ} (hc : 0 < c) (h : a + (c - b) ≤ d) :
    a / c + 1 - b / c ≤ d / c := by
  have e : (d - (a + (c - b))) / c = d / c - a / c - c / c + b / c := by ring
  rw [div_self hc.ne'] at e
  have hnn : 0 ≤ (d - (a + (c - b))) / c := div_nonneg (by linarith) hc.le
  linarith

theorem div_le_one_sub {d b c : ℝ} (hc : 0 < c) (h : d ≤ c - b) : d / c ≤ 1 - b / c := by
  have e : ((c - b) - d) / c = c / c - b / c - d / c := by ring
  rw [div_self hc.ne'] at e
  have hnn : 0 ≤ ((c - b) - d) / c := div_nonneg (by linarith) hc.le
  linarith

theorem div_mono' {a d c : ℝ} (hc : 0 < c) (h : a ≤ d) : a / c ≤ d / c := by
  have e : (d - a) / c = d / c - a / c := by ring
  have hnn : 0 ≤ (d - a) / c := div_nonneg (by linarith) hc.le
  linarith

theorem cardL_pos {m : ℤ} (hm : 0 < m) : (0 : ℝ) < ((Lb m).card : ℝ) :=
  Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨0, Finset.mem_Ico.mpr ⟨le_refl _, hm⟩⟩)

theorem cardR_pos {m : ℤ} (hm : 0 < m) : (0 : ℝ) < ((Rb m).card : ℝ) :=
  Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨6 * m, Finset.mem_Ico.mpr ⟨le_refl _, by omega⟩⟩)

theorem cardS_pos {m : ℤ} (hm : 0 < m) : (0 : ℝ) < ((Sb m).card : ℝ) :=
  Nat.cast_pos.mpr
    (Finset.card_pos.mpr ⟨-(6 * m), Finset.mem_Ioc.mpr ⟨by omega, le_refl _⟩⟩)

/-- `l_i`. -/
def lfrac (m i : ℤ) : ℝ := avg (Lb m) (below x i)
/-- `r_i`. -/
def rfrac (m i : ℤ) : ℝ := avg (Rb m) (below x i)
/-- `s_i`. -/
def sfrac (m i : ℤ) : ℝ := avg (Sb m) (below x i)
/-- `w_i = (l_i - r_i)_+`. -/
def wpos (m i : ℤ) : ℝ := max (lfrac x m i - rfrac x m i) 0
/-- `f = [F]_J`. -/
def fJ (m : ℤ) : ℝ := avg (Jb m) (flag F)

/-- `U_m = |[F]_L - f| + |[B(3m)]_L - [B(3m)]_R|`. -/
def Uerr (m : ℤ) : ℝ :=
  |avg (Lb m) (flag F) - fJ F m|
    + |avg (Lb m) (fun j => B x F j (3 * m)) - avg (Rb m) (fun j => B x F j (3 * m))|

/-- `V_m = |[C(m)]_L - [C(m)]_S| + ∑_{D∈{L,S}} [C(16m) - C(m)]_D`. -/
def Verr (m : ℤ) : ℝ :=
  |avg (Lb m) (fun j => C x F j m) - avg (Sb m) (fun j => C x F j m)|
    + (avg (Lb m) (fun j => C x F j (16 * m) - C x F j m)
      + avg (Sb m) (fun j => C x F j (16 * m) - C x F j m))

/- Scope: the deterministic part of (flagbound).  For `m > 0`, flagged positions
strictly increasing in `x`, and flagged `i ∈ J`, we get `w_i ≥ f - U_m` and
`|l_i - s_i| ≤ V_m`, together with `U_m, V_m ≥ 0`.  The expectation bound
`∑ E(U_m² + V_m²) ≤ C` is not formalized. -/
theorem flagbound (hmono : ∀ a b : ℤ, F a → F b → a < b → x a < x b) {m i : ℤ}
    (hm : 0 < m) (hi : i ∈ Jb m) (hFi : F i) :
    fJ F m - Uerr x F m ≤ wpos x m i ∧ |lfrac x m i - sfrac x m i| ≤ Verr x F m ∧
    0 ≤ Uerr x F m ∧ 0 ≤ Verr x F m := by
  have hcL := cardL_pos hm
  have hcR := cardR_pos hm
  have hcS := cardS_pos hm
  have hiJ := hi
  simp only [Jb, Finset.mem_Ico] at hiJ
  -- block L, flags and B
  have hL : ∑ j ∈ Lb m, (flag F j + (1 - B x F j (3 * m))) ≤ ∑ j ∈ Lb m, below x i j :=
    Finset.sum_le_sum (fun j hj => pt_L x F hmono hi hFi hj)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    nsmul_eq_mul, mul_one] at hL
  have hl : avg (Lb m) (flag F) + 1 - avg (Lb m) (fun j => B x F j (3 * m))
      ≤ lfrac x m i :=
    div_affine_le hcL hL
  -- block R
  have hR : ∑ j ∈ Rb m, below x i j ≤ ∑ j ∈ Rb m, (1 - B x F j (3 * m)) :=
    Finset.sum_le_sum (fun j hj => pt_R x F hmono hi hFi hj)
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at hR
  have hr : rfrac x m i ≤ 1 - avg (Rb m) (fun j => B x F j (3 * m)) :=
    div_le_one_sub hcR hR
  -- C bounds on L
  have hCL1 : ∑ j ∈ Lb m, C x F j m ≤ ∑ j ∈ Lb m, below x i j :=
    Finset.sum_le_sum (fun j hj => by
      simp only [Lb, Finset.mem_Ico] at hj
      exact pt_C_left x F hmono hFi (by omega))
  have hCL2 : ∑ j ∈ Lb m, below x i j ≤ ∑ j ∈ Lb m, C x F j (16 * m) :=
    Finset.sum_le_sum (fun j hj => by
      simp only [Lb, Finset.mem_Ico] at hj
      exact pt_C_right x F hFi (abs_le.mpr ⟨by omega, by omega⟩))
  -- C bounds on S
  have hCS1 : ∑ j ∈ Sb m, C x F j m ≤ ∑ j ∈ Sb m, below x i j :=
    Finset.sum_le_sum (fun j hj => by
      simp only [Sb, Finset.mem_Ioc] at hj
      exact pt_C_left x F hmono hFi (by omega))
  have hCS2 : ∑ j ∈ Sb m, below x i j ≤ ∑ j ∈ Sb m, C x F j (16 * m) :=
    Finset.sum_le_sum (fun j hj => by
      simp only [Sb, Finset.mem_Ioc] at hj
      exact pt_C_right x F hFi (abs_le.mpr ⟨by omega, by omega⟩))
  have hlC1 : avg (Lb m) (fun j => C x F j m) ≤ lfrac x m i := div_mono' hcL hCL1
  have hlC2 : lfrac x m i ≤ avg (Lb m) (fun j => C x F j (16 * m)) := div_mono' hcL hCL2
  have hsC1 : avg (Sb m) (fun j => C x F j m) ≤ sfrac x m i := div_mono' hcS hCS1
  have hsC2 : sfrac x m i ≤ avg (Sb m) (fun j => C x F j (16 * m)) := div_mono' hcS hCS2
  have eL : avg (Lb m) (fun j => C x F j (16 * m) - C x F j m)
      = avg (Lb m) (fun j => C x F j (16 * m)) - avg (Lb m) (fun j => C x F j m) := by
    simp only [avg, Finset.sum_sub_distrib, sub_div]
  have eS : avg (Sb m) (fun j => C x F j (16 * m) - C x F j m)
      = avg (Sb m) (fun j => C x F j (16 * m)) - avg (Sb m) (fun j => C x F j m) := by
    simp only [avg, Finset.sum_sub_distrib, sub_div]
  have hdL : 0 ≤ avg (Lb m) (fun j => C x F j (16 * m) - C x F j m) := by
    unfold avg
    exact div_nonneg
      (Finset.sum_nonneg (fun j _ => sub_nonneg.mpr (C_mono x F (by omega))))
      (Nat.cast_nonneg _)
  have hdS : 0 ≤ avg (Sb m) (fun j => C x F j (16 * m) - C x F j m) := by
    unfold avg
    exact div_nonneg
      (Finset.sum_nonneg (fun j _ => sub_nonneg.mpr (C_mono x F (by omega))))
      (Nat.cast_nonneg _)
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold Uerr wpos
    have hmax := le_max_left (lfrac x m i - rfrac x m i) 0
    have h1 := neg_abs_le (avg (Lb m) (flag F) - fJ F m)
    have h2 := le_abs_self
      (avg (Lb m) (fun j => B x F j (3 * m)) - avg (Rb m) (fun j => B x F j (3 * m)))
    linarith
  · unfold Verr
    rw [eL, eS]
    have h1 := neg_abs_le
      (avg (Lb m) (fun j => C x F j m) - avg (Sb m) (fun j => C x F j m))
    have h2 := le_abs_self
      (avg (Lb m) (fun j => C x F j m) - avg (Sb m) (fun j => C x F j m))
    rw [abs_le]
    constructor <;> linarith
  · unfold Uerr
    exact add_nonneg (abs_nonneg _) (abs_nonneg _)
  · unfold Verr
    exact add_nonneg (abs_nonneg _) (add_nonneg hdL hdS)

end

end MarkovRetention

#print axioms MarkovRetention.flagbound
