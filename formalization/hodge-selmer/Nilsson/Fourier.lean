module

public import Nilsson.Cube
public import Nilsson.Digits
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.RCLike.Basic

/-!
# Finite Fourier and difference bounds for the digit lemma

The level parameter L here starts at zero, so the modulus is 2^(L+1).
Each nonzero character is reduced to conductor 2^(k+1), k ≤ L, with
at least one odd coefficient. Expectations are uniform finite averages.
-/

@[expose] public section
noncomputable section

namespace Nilsson.Digits

open Finset
open scoped BigOperators fwdDiff ComplexConjugate

variable {E D : Type*} [Fintype D]

section Inversion
variable {N : ℕ} [NeZero N] [DecidableEq D]

/-- The character of the product indexed by a coefficient vector. -/
def fourierChar (a y : D → ZMod N) : ℂ := ZMod.stdAddChar (∑ i, a i * y i)

omit [DecidableEq D] in
lemma fourierChar_norm (a y : D → ZMod N) : ‖fourierChar a y‖ = 1 :=
  Circle.norm_coe _

lemma fourierChar_sum (y : D → ZMod N) (hy : y ≠ 0) :
    ∑ a, fourierChar a y = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, y i ≠ 0 := by
    by_contra! h
    exact hy (funext h)
  let e : D → ZMod N := Pi.single i 1
  have he : fourierChar e y ≠ 1 := by
    rw [fourierChar, ← (ZMod.stdAddChar (N := N)).map_zero_eq_one,
      ZMod.injective_stdAddChar.ne_iff]
    simpa [e, Pi.single_apply, ite_mul] using hi
  have h : (∑ a, fourierChar a y) * fourierChar e y = ∑ a, fourierChar a y := by
    rw [Finset.sum_mul]
    apply Fintype.sum_equiv (Equiv.addRight e)
    intro a
    change fourierChar a y * fourierChar e y = fourierChar (a + e) y
    simp only [fourierChar, Pi.add_apply, add_mul, sum_add_distrib, AddChar.map_add_eq_mul]
  by_contra hn
  exact he (mul_left_cancel₀ hn (h.trans (mul_one _).symm))

/-- If one target is omitted, the total bias of the nonidentity
characters is at least one. -/
theorem missing_bias [Fintype E] [Nonempty E] (F : E → D → ZMod N)
    (y : D → ZMod N) (hy : ∀ s, F s ≠ y) :
    1 ≤ ∑ a ∈ univ.erase (0 : D → ZMod N), ‖𝔼 s, fourierChar a (F s)‖ := by
  let g := fun a => 𝔼 s, fourierChar a (F s - y)
  have hz : ∑ a, g a = 0 := by
    unfold g
    rw [← expect_sum_comm]
    simp only [fourierChar_sum _ (sub_ne_zero.mpr (hy _)), Fintype.expect_const]
  have hzero : g 0 = 1 := by simp [g, fourierChar]
  rw [← sum_erase_add _ _ (mem_univ 0), hzero] at hz
  have hn (a) : ‖g a‖ = ‖𝔼 s, fourierChar a (F s)‖ := by
    have hg : g a = (𝔼 s, fourierChar a (F s)) / fourierChar a y := by
      simp only [g, fourierChar, Pi.sub_apply, mul_sub, sum_sub_distrib,
        AddChar.map_sub_eq_div, expect_div]
    rw [hg, norm_div, fourierChar_norm, div_one]
  simpa only [eq_neg_of_add_eq_zero_left hz, norm_neg, norm_one, hn] using
    norm_sum_le (univ.erase (0 : D → ZMod N)) g

/-- Quantitative finite inversion with threshold 1/|target|. -/
theorem surjective_of_bias_bound [Fintype E] [Nonempty E] (F : E → D → ZMod N)
    (bias : ∀ a ≠ 0, ‖𝔼 s, fourierChar a (F s)‖ ≤ (Fintype.card (D → ZMod N) : ℝ)⁻¹) :
    Function.Surjective F := by
  intro y
  by_contra! hy
  have hp := Fintype.card_pos (α := D → ZMod N)
  have h := (missing_bias F y hy).trans
    (Finset.sum_le_sum fun a ha => bias a (mem_erase.mp ha).1)
  rw [sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ _), card_univ,
    Nat.cast_sub hp, Nat.cast_one, ← div_eq_mul_inv] at h
  have h' := (le_div_iff₀ (by exact_mod_cast hp : 0 < (Fintype.card (D → ZMod N) : ℝ))).mp h
  linarith

end Inversion

private lemma divide_coefficients {n : ℕ} (a : D → ℤ)
    (ha : ¬ ∀ i, (2:ℤ)^n ∣ a i) :
    ∃ (k t : ℕ) (c : D → ℤ), n = t + (k+1) ∧ (∃ i, (c i : ZMod 2) ≠ 0) ∧
      ∀ i, a i = 2^t * c i := by
  induction n generalizing a with
  | zero => simp at ha
  | succ n ih =>
    by_cases h : ∀ i, 2 ∣ a i
    · choose b hb using h
      have h' : ¬ ∀ i, (2:ℤ)^n ∣ b i := by
        intro hd
        apply ha
        intro i
        rw [hb, pow_succ']
        exact mul_dvd_mul_left _ (hd i)
      obtain ⟨k, t, c, he, hc, hb'⟩ := ih b h'
      exact ⟨k, t+1, c, by omega, hc, fun i => by rw [hb, hb', pow_succ', mul_assoc]⟩
    · push Not at h
      obtain ⟨i, hi⟩ := h
      refine ⟨n, 0, a, by omega, ⟨i, ?_⟩, by simp⟩
      simpa only [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_ofNat] using hi

/-- A nonzero frequency can be normalized to have an odd coefficient. -/
lemma frequency {L : ℕ} (a : D → ZMod (2^(L+1))) (ha : a ≠ 0) :
    ∃ (k t : ℕ) (c : D → ℤ), L+1 = t+(k+1) ∧ (∃ i, (c i : ZMod 2) ≠ 0) ∧
      ∀ i, a i = ↑((2:ℤ)^t * c i) := by
  choose z hz using fun i => ZMod.intCast_surjective (a i)
  have h : ¬ ∀ i, (2:ℤ)^(L+1) ∣ z i := by
    intro hd
    apply ha
    funext i
    rw [← hz, Pi.zero_apply, ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa using hd i
  obtain ⟨k, t, c, he, hc, ha'⟩ := divide_coefficients z h
  exact ⟨k, t, c, he, hc, fun i => by rw [← ha', hz]⟩

lemma scale_char (k t : ℕ) (z : ℤ) :
    ZMod.stdAddChar (N := 2^(t+(k+1))) ↑((2:ℤ)^t * z) =
    ZMod.stdAddChar (N := 2^(k+1)) ↑z := by
  rw [ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  rw [pow_add]
  field_simp

/-- Weighted digit map in the manuscript, with L+1 levels. -/
def output (P : D → ℕ → E → ℤ) (L : ℕ) (s : E) (i : D) : ZMod (2^(L+1)) :=
  ↑(∑ j ∈ range (L+1), (2:ℤ)^j * P i j s)

lemma character_phase (P : D → ℕ → E → ℤ) (L k t : ℕ) (c : D → ℤ)
    (he : L+1 = t+(k+1)) (a : D → ZMod (2^(L+1)))
    (ha : ∀ i, a i = ↑((2:ℤ)^t * c i)) (s : E) :
    fourierChar a (output P L s) = ZMod.stdAddChar (N := 2^(k+1)) ↑(phase P L c s) := by
  have h : (∑ i, a i * output P L s i) = ↑((2:ℤ)^t * phase P L c s) := by
    simp only [ha, output, phase, Finset.mul_sum, mul_assoc, Int.cast_sum, Int.cast_mul]
  rw [fourierChar, h]
  exact (show ∀ n : ℕ, n = t+(k+1) →
    ZMod.stdAddChar (N := 2^n) ↑((2:ℤ)^t * phase P L c s) =
      ZMod.stdAddChar (N := 2^(k+1)) ↑(phase P L c s)
    from fun n hn => by subst n; exact scale_char ..) (L+1) he

section Difference

variable [Fintype E] {N : ℕ} [NeZero N]

/-- Average of a phase of denominator N. -/
def avgChar (N : ℕ) [NeZero N] (F : E → ℤ) : ℂ :=
  𝔼 s, ZMod.stdAddChar (N := N) ↑(F s)

private lemma re_expect (f : E → ℂ) : (𝔼 x, f x).re = 𝔼 x, (f x).re := by
  simp [Fintype.expect_eq_sum_div_card, Complex.div_re, Complex.re_sum]
  field_simp

private lemma conj_expect (f : E → ℂ) : conj (𝔼 x, f x) = 𝔼 x, conj (f x) := by
  simp [Fintype.expect_eq_sum_div_card]

variable [AddCommGroup E]

/-- The first character correlation is exactly the squared bias. -/
lemma bias_square (F : E → ℤ) :
    ‖avgChar N F‖ ^ 2 = 𝔼 y, (avgChar N (Δ_[y] F)).re := by
  let e := fun x => ZMod.stdAddChar (N := N) ↑(F x)
  have he (x : E) : ‖e x‖ = 1 := Circle.norm_coe _
  have corr (y s : E) :
      ZMod.stdAddChar (N := N) ↑(Δ_[y] F s) = e (s+y) * conj (e s) := by
    rw [fwdDiff, Int.cast_sub, AddChar.map_sub_eq_div, div_eq_mul_inv,
      ← Complex.inv_eq_conj (he s)]
  have step (s : E) : (𝔼 y, e (s+y) * conj (e s)) = avgChar N F * conj (e s) := by
    rw [← expect_mul]
    congr 1
    exact Fintype.expect_equiv (Equiv.addLeft s) _ e (fun _ => rfl)
  have h : (𝔼 y, avgChar N (Δ_[y] F)) = avgChar N F * conj (avgChar N F) := by
    unfold avgChar
    simp_rw [corr]
    rw [expect_comm]
    simp_rw [step]
    rw [← mul_expect, ← conj_expect]
    rfl
  rw [← re_expect, h, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

omit [AddCommGroup E] in
private lemma expect_pow_two_pow [Nonempty E] (f : E → ℝ) (n : ℕ) :
    (𝔼 x, f x) ^ (2^n) ≤ 𝔼 x, (f x) ^ (2^n) := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    have h : (𝔼 x, f x) ^ 2 ≤ 𝔼 x, (f x)^2 := by
      simpa only [mul_one, one_pow, Fintype.expect_const] using
        expect_mul_sq_le_sq_mul_sq univ f (fun _ => 1)
    simp_rw [pow_succ', pow_mul]
    exact (pow_le_pow_left₀ (sq_nonneg _) h _).trans (ih (fun x => (f x)^2))

omit [AddCommGroup E] in
/-- Uniform averaging over a tuple can be done one increment at a time. -/
lemma expect_cons {n : ℕ} (f : (Fin (n+1) → E) → ℝ) :
    (𝔼 v, f v) = 𝔼 y, 𝔼 v : Fin n → E, f (Fin.cons y v) := by
  let e := Fin.consEquiv (fun _ : Fin (n+1) => E)
  have h := Fintype.expect_equiv e (fun p => f (e p)) f (fun _ => rfl)
  rw [← h, ← univ_product_univ, expect_product]
  rfl

/-- Repeated Cauchy–Schwarz. The tuple has n further increments
after the first, which has been averaged out using `bias_square`. -/
theorem bias_cauchy (F : E → ℤ) (n : ℕ) :
    ‖avgChar N F‖^(2^(n+1)) ≤ 𝔼 v : Fin (n+1) → E, (avgChar N (cube F (n+1) v)).re := by
  induction n generalizing F with
  | zero =>
    rw [expect_cons]
    simp only [cube_succ, cube_zero, Fin.cons_zero, Fintype.expect_const,
      zero_add, pow_one, bias_square]
    exact le_rfl
  | succ n ih =>
    rw [pow_succ' _ (n+1), pow_mul, bias_square, expect_cons]
    apply (expect_pow_two_pow _ (n+1)).trans
    apply expect_le_expect
    intro y _
    have h : (avgChar N (Δ_[y] F)).re ^ (2^(n+1)) ≤
        ‖avgChar N (Δ_[y] F)‖ ^ (2^(n+1)) := by
      rw [pow_succ', pow_mul, pow_mul]
      exact pow_le_pow_left₀ (sq_nonneg _) (sq_le_sq.mpr
        ((Complex.abs_re_le_norm _).trans (le_abs_self _))) _
    apply h.trans
    simpa only [cube_succ, Fin.cons_zero, Fin.tail_cons] using ih (Δ_[y] F)

end Difference
section Tensor
variable [Fintype E] [AddCommGroup E] [Module (ZMod 2) E]

/-- The factor 2^k in the modulus 2^(k+1) represents a sign. -/
lemma sign_char (k : ℕ) (z : ZMod 2) :
    (ZMod.stdAddChar (N := 2^(k+1)) ↑((2^k : ℕ) * z.val)).re =
      if z = 0 then 1 else -1 := by
  by_cases h : z = 0
  · simp [h]
  have hz : z.val = 1 := by
    have := z.val_lt
    have h' := (ZMod.val_eq_zero z).not.mpr h
    omega
  have he : ZMod.stdAddChar (N := 2^(k+1)) ↑((2^k : ℕ) * z.val) =
      Complex.exp (Real.pi * Complex.I) := by
    rw [← Int.cast_natCast, ZMod.stdAddChar_coe, hz, mul_one]
    congr 1
    push_cast
    rw [pow_succ]
    field_simp
  rw [he, Complex.exp_pi_mul_I]
  simp [h]

/-- Tensor of order k+2 with its last variable curried. -/
abbrev BinaryTensor (E : Type*) [AddCommGroup E] [Module (ZMod 2) E] (k : ℕ) :=
  MultilinearMap (RingHom.id (ZMod 2)) (fun _ : Fin (k+1) => E) (E →ₗ[ZMod 2] ZMod 2)

def signAvg {k : ℕ} (T : BinaryTensor E k) : ℝ :=
  𝔼 y, 𝔼 x, if T x y = 0 then (1:ℝ) else -1

/-- The quantitative bias-to-sign-average implication from §8.1. -/
theorem tensor_bias (F : E → ℤ) (k : ℕ) (T : BinaryTensor E k)
    (top : ∀ x y s, (↑(cube (Δ_[y] F) (k+1) x s) : ZMod (2^(k+1))) =
      ↑((2^k : ℕ) * (T x y).val)) :
    ‖avgChar (2^(k+1)) F‖^(2^(k+2)) ≤ signAvg T := by
  have h := bias_cauchy (N := 2^(k+1)) F (k+1)
  rw [expect_cons] at h
  simp only [cube_succ F, Fin.cons_zero, Fin.tail_cons, avgChar, top,
    Fintype.expect_const, sign_char] at h
  exact h

/-- A partition decomposition with at most r terms. The factor omitting
the curried variable has nonempty support among the first k+1 slots. -/
def PartitionLe {k : ℕ} (T : BinaryTensor E k) (r : ℕ) : Prop :=
  ∃ (n : ℕ) (_ : n ≤ r) (A : Fin n → Finset (Fin (k+1))),
    (∀ i, (A i).Nonempty) ∧
    ∃ (f : ∀ i, MultilinearMap (RingHom.id (ZMod 2)) (fun _ : ↥(A i) => E) (ZMod 2))
      (g : ∀ i, MultilinearMap (RingHom.id (ZMod 2)) (fun _ : ↥((A i)ᶜ) => E)
        (E →ₗ[ZMod 2] ZMod 2)),
      ∀ x, T x = ∑ i, f i (fun a => x a.val) • g i (fun a => x a.val)

end Tensor

/-- External Janzer–Milićević input. This condition is uniform in the
dimension, the phase, and the number of bits. Its statement is independent
of both polynomials and the desired surjectivity conclusion. -/
def TensorInverse : Prop :=
  ∀ (k : ℕ) (δ : ℝ), 0 < δ → ∃ r : ℕ,
    ∀ (E : Type) [AddCommGroup E] [Module (ZMod 2) E] [Fintype E]
      (T : BinaryTensor E k), δ ≤ signAvg T → PartitionLe T r

end Nilsson.Digits
