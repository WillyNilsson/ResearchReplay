import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Normed.Module.Seminorm.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# SchreierDistort

The final distortion step in the proof of Theorem `ans` (Nilsson, `schreier.tex`).

The ambient space `E` is a real normed space, whose norm plays the role of `‖·‖_p`.
`q` is the starting norm, given as a seminorm with `a‖z‖ ≤ q z ≤ b‖z‖`.
`N` is the distorting norm `N_i`.

The output of Theorem `sim`, applied at the labels `i` and `i+1`, is an explicit hypothesis.
It provides a strictly increasing subsequence `φ` of the block sequence `v` with these properties:
* every `n` distinct members `v (φ k)` span a unit vector `x` with `N x = 1`;
* every `n'` distinct members span a unit vector `y` with `N y ≤ ε`.

The choice of `i` with `a/(bε) > t` appears as `t * ε * b < a`.

The theorem proves the rest of the argument.
It selects two successive late blocks `F1 < F2` of original indices.
Their union `F` satisfies `0 < card F ≤ min F`, so it lies in the Schreier family.
It then produces `q`-normalized vectors `x ∈ span (v '' F1)` and `y ∈ span (v '' F2)`
with `N x > t * N y`.
-/

namespace SchreierDistort

-- Scope: the final combinatorial selection and normalization step of Theorem `ans`.
-- The outputs of Theorem `sim` (the subsequence and its witnesses) are explicit hypotheses.
theorem distortion_final
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q N : Seminorm ℝ E) (a b ε t : ℝ) (ha : 0 < a) (hε : 0 < ε)
    (hqa : ∀ z, a * ‖z‖ ≤ q z) (hqb : ∀ z, q z ≤ b * ‖z‖)
    (hratio : t * ε * b < a)
    (v : ℕ → E) (φ : ℕ → ℕ) (hφ : StrictMono φ) (n n' : ℕ)
    (hwit1 : ∀ S : Finset ℕ, S.card = n →
      ∃ x ∈ Submodule.span ℝ ((fun k => v (φ k)) '' (S : Set ℕ)), ‖x‖ = 1 ∧ N x = 1)
    (hwit2 : ∀ S : Finset ℕ, S.card = n' →
      ∃ y ∈ Submodule.span ℝ ((fun k => v (φ k)) '' (S : Set ℕ)), ‖y‖ = 1 ∧ N y ≤ ε) :
    ∃ F1 F2 : Finset ℕ, (∀ i ∈ F1, ∀ j ∈ F2, i < j) ∧ Disjoint F1 F2 ∧
      0 < (F1 ∪ F2).card ∧ (∀ k ∈ F1 ∪ F2, (F1 ∪ F2).card ≤ k) ∧
      ∃ x y : E, x ∈ Submodule.span ℝ (v '' (F1 : Set ℕ)) ∧
        y ∈ Submodule.span ℝ (v '' (F2 : Set ℕ)) ∧
        q x = 1 ∧ q y = 1 ∧ t * N y < N x := by
  -- the first length is positive, since the empty span contains no unit vector
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · exfalso
      obtain ⟨x, hx, hxn, -⟩ := hwit1 ∅ (by rw [Finset.card_empty, h0])
      simp only [Finset.coe_empty, Set.image_empty, Submodule.span_empty,
        Submodule.mem_bot] at hx
      rw [hx, norm_zero] at hxn
      norm_num at hxn
    · exact h0
  have hspan : ∀ S : Finset ℕ, (fun k => v (φ k)) '' (S : Set ℕ)
      = v '' ((S.image φ : Finset ℕ) : Set ℕ) := by
    intro S
    rw [Finset.coe_image, Set.image_image]
  obtain ⟨x, hx, hxn, hxN⟩ :=
    hwit1 (Finset.Ico (n + n') (n + n' + n)) (by rw [Nat.card_Ico]; omega)
  obtain ⟨y, hy, hyn, hyN⟩ :=
    hwit2 (Finset.Ico (n + n' + n) (n + n' + n + n')) (by rw [Nat.card_Ico]; omega)
  have horder : ∀ i ∈ (Finset.Ico (n + n') (n + n' + n)).image φ,
      ∀ j ∈ (Finset.Ico (n + n' + n) (n + n' + n + n')).image φ, i < j := by
    intro i hi j hj
    obtain ⟨i', hi', rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨j', hj', rfl⟩ := Finset.mem_image.mp hj
    apply hφ
    have h1 := Finset.mem_Ico.mp hi'
    have h2 := Finset.mem_Ico.mp hj'
    omega
  refine ⟨(Finset.Ico (n + n') (n + n' + n)).image φ,
    (Finset.Ico (n + n' + n) (n + n' + n + n')).image φ, horder, ?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro k hk1 hk2
    exact lt_irrefl k (horder k hk1 k hk2)
  · apply Finset.card_pos.mpr
    exact ⟨φ (n + n'), Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨n + n', Finset.mem_Ico.mpr ⟨le_refl _, by omega⟩, rfl⟩)⟩
  · intro k hk
    have hcard : ((Finset.Ico (n + n') (n + n' + n)).image φ ∪
        (Finset.Ico (n + n' + n) (n + n' + n + n')).image φ).card ≤ n + n' := by
      refine le_trans (Finset.card_union_le _ _) ?_
      rw [Finset.card_image_of_injective _ hφ.injective,
        Finset.card_image_of_injective _ hφ.injective, Nat.card_Ico, Nat.card_Ico]
      omega
    rcases Finset.mem_union.mp hk with h | h
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
      have h1 : i ≤ φ i := hφ.id_le i
      have h2 := Finset.mem_Ico.mp hi
      omega
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
      have h1 : i ≤ φ i := hφ.id_le i
      have h2 := Finset.mem_Ico.mp hi
      omega
  -- normalization in q
  have hqx : 0 < q x := by
    have := hqa x
    rw [hxn, mul_one] at this
    linarith
  have hqy : 0 < q y := by
    have := hqa y
    rw [hyn, mul_one] at this
    linarith
  have hqxb : q x ≤ b := by
    have := hqb x
    rw [hxn, mul_one] at this
    exact this
  have hqya : a ≤ q y := by
    have := hqa y
    rw [hyn, mul_one] at this
    exact this
  have hNy0 : 0 ≤ N y := by
    have h0 := map_add_le_add N y (-y)
    simp only [add_neg_cancel, map_zero, map_neg_eq_map] at h0
    linarith
  have key : t * (N y * q x) < q y := by
    rcases le_or_gt t 0 with ht | ht
    · have h1 : 0 ≤ (-t) * (N y * q x) :=
        mul_nonneg (neg_nonneg.mpr ht) (mul_nonneg hNy0 hqx.le)
      linarith
    · have h1 : N y * q x ≤ ε * b := mul_le_mul hyN hqxb hqx.le hε.le
      have h2 : t * (N y * q x) ≤ t * (ε * b) := mul_le_mul_of_nonneg_left h1 ht.le
      linarith
  refine ⟨(q x)⁻¹ • x, (q y)⁻¹ • y, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hspan]
    exact Submodule.smul_mem _ _ hx
  · rw [← hspan]
    exact Submodule.smul_mem _ _ hy
  · rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hqx)]
    exact inv_mul_cancel₀ hqx.ne'
  · rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hqy)]
    exact inv_mul_cancel₀ hqy.ne'
  · rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hqx), abs_of_pos (inv_pos.mpr hqy), hxN]
    have hpos : 0 < (q y)⁻¹ * (q x)⁻¹ := mul_pos (inv_pos.mpr hqy) (inv_pos.mpr hqx)
    have hxinv : q x * (q x)⁻¹ = 1 := mul_inv_cancel₀ hqx.ne'
    have hyinv : q y * (q y)⁻¹ = 1 := mul_inv_cancel₀ hqy.ne'
    have e1 : t * ((q y)⁻¹ * N y) = (t * (N y * q x)) * ((q y)⁻¹ * (q x)⁻¹) := by
      linear_combination (-(t * (q y)⁻¹ * N y)) * hxinv
    have e2 : (q x)⁻¹ * 1 = q y * ((q y)⁻¹ * (q x)⁻¹) := by
      linear_combination (-(q x)⁻¹) * hyinv
    rw [e1, e2]
    exact mul_lt_mul_of_pos_right key hpos

end SchreierDistort

#print axioms SchreierDistort.distortion_final
