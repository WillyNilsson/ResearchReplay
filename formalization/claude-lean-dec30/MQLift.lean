import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# MQLift: the finite averaging lift at the first-coefficient stage

Formalized here, with all discrete algebra and quantifiers proved:

* `product_device`: the Cheng–Liu bounded product device `P_σ(b)`, built from the
  imaginary part of `‖b‖ ∏ (1 + i σ_i b_i/‖b‖)`. It satisfies `E_σ[σ_j P_σ(b)] = b_j`
  and `P_σ(b)^2 ≤ e ‖b‖^2`.
* `bessel_E`: Bessel's inequality for the orthonormal signs.
* `tree_lift`: lifting a root value and edge increments along tree paths.
  We get `E_σ[σ H_σ] = Ṽ` and a Lipschitz bound by the symmetric-difference
  (tree-distance) edges.
* `lift_bound`: the estimate (liftbound) `‖V - E[σ G_σ]‖₂ ≤ C₁ + C₂`.
* `level_comparison`: the level-set comparison `L ≤ W ≤ √2 L`.
* `cotype_pairing` and `cotype_bound`: the pairing step and the uniform cotype bound.

The external analytic inputs are taken as explicit hypotheses:
* the extension lemma and metric comparison, giving `Ṽ` and `C₁`;
* the scalar Khintchine inequality `hKh`;
* the duality/definition of `N₀` for Lipschitz tests, the second part of `hLift`.
-/

namespace MQLift

open Finset

variable {n : ℕ}

/-- Real value of a Boolean sign. -/
noncomputable def sgn (b : Bool) : ℝ := if b then 1 else -1

lemma sgn_true : sgn true = 1 := by simp [sgn]
lemma sgn_false : sgn false = -1 := by simp [sgn]
lemma sgn_sq (b : Bool) : sgn b ^ 2 = 1 := by cases b <;> norm_num [sgn]

/-- Euclidean norm on `ℝ^n`. -/
noncomputable def nrm (b : Fin n → ℝ) : ℝ := Real.sqrt (∑ i, b i ^ 2)

/-- Expectation over uniformly random signs. -/
noncomputable def E (F : (Fin n → Bool) → ℝ) : ℝ := (1/2 : ℝ) ^ n * ∑ σ, F σ

lemma half_pow_mul (n : ℕ) : (1/2 : ℝ) ^ n * 2 ^ n = 1 := by
  rw [← mul_pow]; norm_num

lemma nrm_nonneg (b : Fin n → ℝ) : 0 ≤ nrm b := Real.sqrt_nonneg _

lemma nrm_sq (b : Fin n → ℝ) : nrm b ^ 2 = ∑ i, b i ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg (b i)))

lemma unit_sum (b : Fin n → ℝ) (h : nrm b ≠ 0) : ∑ i, (b i / nrm b) ^ 2 = 1 := by
  simp_rw [div_pow, div_eq_mul_inv]
  rw [← Finset.sum_mul, ← nrm_sq b]
  exact mul_inv_cancel₀ (pow_ne_zero 2 h)

lemma prod_ite_single {β : Type*} [CommMonoid β] (j : Fin n) (a : Fin n → β) :
    ∏ i, (if i = j then a i else 1) = a j := by
  rw [Finset.prod_eq_single j]
  · exact if_pos rfl
  · intro i _ hi; exact if_neg hi
  · intro h; exact absurd (Finset.mem_univ j) h

/-- Factorization of sums of products over sign vectors. -/
lemma factor {β : Type*} [CommSemiring β] (f : Fin n → Bool → β) :
    ∑ σ : Fin n → Bool, ∏ i, f i (σ i) = ∏ i, ∑ b, f i b := by
  first
    | exact (Fintype.prod_sum f).symm
    | (rw [Finset.prod_univ_sum, Fintype.piFinset_univ])
    | (rw [Finset.prod_univ_sum]; simp)

lemma card_sum (n : ℕ) : ∑ σ : Fin n → Bool, (1:ℝ) = 2 ^ n := by
  have h := factor (fun (_ : Fin n) (_ : Bool) => (1:ℝ))
  simp only [Finset.prod_const_one] at h
  rw [h, Fintype.sum_bool, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  norm_num

/-- Monotonicity of finite products of nonnegative reals. -/
lemma prod_le_prod_aux {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  revert h0 h1
  refine Finset.induction_on s ?_ ?_
  · intro _ _; simp
  · intro a s ha ih h0 h1
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hf := h0 a (Finset.mem_insert_self a s)
    have hfg := h1 a (Finset.mem_insert_self a s)
    have ih' := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    have hP : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hfg ih' hP (le_trans hf hfg)

/-! ### Orthogonality of the signs and Bessel's inequality -/

noncomputable def hfun (k j i : Fin n) (b : Bool) : ℝ :=
  (if i = k then sgn b else 1) * (if i = j then sgn b else 1)

lemma hfun_diag (k i : Fin n) : ∑ b, hfun k k i b = 2 := by
  by_cases hi : i = k
  · subst hi; simp [hfun, Fintype.sum_bool, sgn_true, sgn_false] <;> norm_num
  · simp [hfun, hi, Fintype.sum_bool] <;> norm_num

lemma orth (k j : Fin n) :
    ∑ σ : Fin n → Bool, sgn (σ k) * sgn (σ j) = if k = j then (2:ℝ) ^ n else 0 := by
  have h1 : ∀ σ : Fin n → Bool, sgn (σ k) * sgn (σ j) = ∏ i, hfun k j i (σ i) := by
    intro σ
    simp only [hfun]
    rw [Finset.prod_mul_distrib, prod_ite_single, prod_ite_single]
  rw [Finset.sum_congr rfl (fun σ _ => h1 σ), factor (hfun k j)]
  by_cases hkj : k = j
  · subst hkj
    rw [if_pos rfl, Finset.prod_congr rfl (fun i _ => hfun_diag _ i), Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  · rw [if_neg hkj]
    apply Finset.prod_eq_zero (Finset.mem_univ k)
    simp [hfun, hkj, Fintype.sum_bool, sgn_true, sgn_false] <;> norm_num

lemma pairing (F : (Fin n → Bool) → ℝ) (c : Fin n → ℝ) :
    ∑ σ : Fin n → Bool, F σ * ∑ j, c j * sgn (σ j)
      = ∑ j, c j * ∑ σ : Fin n → Bool, sgn (σ j) * F σ := by
  calc ∑ σ : Fin n → Bool, F σ * ∑ j, c j * sgn (σ j)
      = ∑ σ : Fin n → Bool, ∑ j, c j * (sgn (σ j) * F σ) := by
        apply Finset.sum_congr rfl; intro σ _; rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _; ring
    _ = ∑ j, ∑ σ : Fin n → Bool, c j * (sgn (σ j) * F σ) := Finset.sum_comm
    _ = ∑ j, c j * ∑ σ : Fin n → Bool, sgn (σ j) * F σ := by
        apply Finset.sum_congr rfl; intro j _; rw [Finset.mul_sum]

lemma orth_expand (c : Fin n → ℝ) :
    ∑ σ : Fin n → Bool, (∑ j, c j * sgn (σ j)) ^ 2 = 2 ^ n * ∑ j, c j ^ 2 := by
  have h : ∀ k : Fin n, ∑ σ : Fin n → Bool, sgn (σ k) * ∑ j, c j * sgn (σ j) = 2 ^ n * c k := by
    intro k
    have hp : ∑ σ : Fin n → Bool, sgn (σ k) * ∑ j, c j * sgn (σ j)
        = ∑ j, c j * ∑ σ : Fin n → Bool, sgn (σ j) * sgn (σ k) :=
      pairing (fun σ => sgn (σ k)) c
    rw [hp]
    simp_rw [orth]
    rw [Finset.sum_eq_single k]
    · rw [if_pos rfl]; ring
    · intro j _ hj; rw [if_neg hj, mul_zero]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  calc ∑ σ : Fin n → Bool, (∑ j, c j * sgn (σ j)) ^ 2
      = ∑ σ : Fin n → Bool, (∑ j, c j * sgn (σ j)) * ∑ j, c j * sgn (σ j) := by
        apply Finset.sum_congr rfl; intro σ _; ring
    _ = ∑ k, c k * ∑ σ : Fin n → Bool, sgn (σ k) * ∑ j, c j * sgn (σ j) :=
        pairing (fun σ => ∑ j, c j * sgn (σ j)) c
    _ = ∑ k, c k * (2 ^ n * c k) := by
        apply Finset.sum_congr rfl; intro k _; rw [h k]
    _ = 2 ^ n * ∑ j, c j ^ 2 := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring

lemma bessel_aux (F : (Fin n → Bool) → ℝ) (c : Fin n → ℝ)
    (hc : ∀ j, c j = ∑ σ : Fin n → Bool, sgn (σ j) * F σ) :
    ∑ j, c j ^ 2 ≤ 2 ^ n * ∑ σ : Fin n → Bool, F σ ^ 2 := by
  have hN : (0:ℝ) < 2 ^ n := pow_pos (by norm_num) n
  have hA : ∑ σ : Fin n → Bool, F σ * ∑ j, c j * sgn (σ j) = ∑ j, c j ^ 2 := by
    rw [pairing]; apply Finset.sum_congr rfl; intro j _; rw [← hc j]; ring
  have hB := orth_expand c
  have hexp : ∑ σ : Fin n → Bool, ((2:ℝ) ^ n * F σ - ∑ j, c j * sgn (σ j)) ^ 2
      = ((2:ℝ) ^ n) ^ 2 * ∑ σ : Fin n → Bool, F σ ^ 2
        - 2 * 2 ^ n * ∑ σ : Fin n → Bool, F σ * ∑ j, c j * sgn (σ j)
        + ∑ σ : Fin n → Bool, (∑ j, c j * sgn (σ j)) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro σ _; ring
  have hnn : 0 ≤ ∑ σ : Fin n → Bool, ((2:ℝ) ^ n * F σ - ∑ j, c j * sgn (σ j)) ^ 2 :=
    Finset.sum_nonneg (fun σ _ => sq_nonneg _)
  rw [hexp, hA, hB] at hnn
  nlinarith

lemma bessel (F : (Fin n → Bool) → ℝ) :
    ∑ j, (∑ σ : Fin n → Bool, sgn (σ j) * F σ) ^ 2 ≤ 2 ^ n * ∑ σ : Fin n → Bool, F σ ^ 2 :=
  bessel_aux F (fun j => ∑ σ : Fin n → Bool, sgn (σ j) * F σ) (fun j => rfl)

-- Scope: Bessel's inequality for the orthonormal signs, normalized form
-- ‖E_σ[σ F(σ)]‖₂² ≤ E_σ[F(σ)²].
theorem bessel_E (F : (Fin n → Bool) → ℝ) :
    nrm (fun j => E (fun σ => sgn (σ j) * F σ)) ^ 2 ≤ E (fun σ => F σ ^ 2) := by
  have h : nrm (fun j => E (fun σ => sgn (σ j) * F σ)) ^ 2
      = ∑ j, (E (fun σ => sgn (σ j) * F σ)) ^ 2 := nrm_sq _
  rw [h]
  simp only [E]
  have hb := bessel F
  calc ∑ j, ((1/2:ℝ) ^ n * ∑ σ : Fin n → Bool, sgn (σ j) * F σ) ^ 2
      = ((1/2:ℝ) ^ n) ^ 2 * ∑ j, (∑ σ : Fin n → Bool, sgn (σ j) * F σ) ^ 2 := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
    _ ≤ ((1/2:ℝ) ^ n) ^ 2 * (2 ^ n * ∑ σ : Fin n → Bool, F σ ^ 2) :=
        mul_le_mul_of_nonneg_left hb (sq_nonneg _)
    _ = (1/2:ℝ) ^ n * ∑ σ : Fin n → Bool, F σ ^ 2 := by
        rw [show ((1/2:ℝ) ^ n) ^ 2 * (2 ^ n * ∑ σ : Fin n → Bool, F σ ^ 2)
            = ((1/2:ℝ) ^ n * 2 ^ n) * ((1/2:ℝ) ^ n * ∑ σ : Fin n → Bool, F σ ^ 2) by ring,
          half_pow_mul, one_mul]

/-! ### The bounded product device -/

/-- `∏ (1 + i σ_i t_i)`. -/
noncomputable def prodC (t : Fin n → ℝ) (σ : Fin n → Bool) : ℂ :=
  ∏ i, (1 + Complex.I * ((sgn (σ i) * t i : ℝ) : ℂ))

noncomputable def gfun (t : Fin n → ℝ) (j i : Fin n) (b : Bool) : ℂ :=
  (if i = j then ((sgn b : ℝ) : ℂ) else 1) * (1 + Complex.I * ((sgn b * t i : ℝ) : ℂ))

lemma sum_gfun (t : Fin n → ℝ) (j i : Fin n) :
    ∑ b, gfun t j i b = 2 * (if i = j then Complex.I * ((t j : ℝ) : ℂ) else 1) := by
  by_cases h : i = j
  · subst h
    simp [gfun, Fintype.sum_bool, sgn_true, sgn_false] <;> ring
  · simp [gfun, h, Fintype.sum_bool, sgn_true, sgn_false] <;> ring

lemma sum_sign_prodC (t : Fin n → ℝ) (j : Fin n) :
    ∑ σ : Fin n → Bool, ((sgn (σ j) : ℝ) : ℂ) * prodC t σ
      = ((2 ^ n * t j : ℝ) : ℂ) * Complex.I := by
  have h1 : ∀ σ : Fin n → Bool,
      ((sgn (σ j) : ℝ) : ℂ) * prodC t σ = ∏ i, gfun t j i (σ i) := by
    intro σ
    simp only [gfun, prodC]
    rw [Finset.prod_mul_distrib, prod_ite_single]
  rw [Finset.sum_congr rfl (fun σ _ => h1 σ), factor (gfun t j),
    Finset.prod_congr rfl (fun i _ => sum_gfun t j i), Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, prod_ite_single]
  push_cast
  ring

lemma sum_sign_im (t : Fin n → ℝ) (j : Fin n) :
    ∑ σ : Fin n → Bool, sgn (σ j) * (prodC t σ).im = 2 ^ n * t j := by
  have h := congrArg Complex.im (sum_sign_prodC t j)
  rw [Complex.im_sum, Complex.mul_I_im, Complex.ofReal_re] at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

lemma normSq_one_add (x : ℝ) : Complex.normSq (1 + Complex.I * (x : ℂ)) = 1 + x ^ 2 := by
  rw [Complex.normSq_apply]
  simp <;> ring

lemma im_sq_le (t : Fin n → ℝ) (σ : Fin n → Bool) :
    (prodC t σ).im ^ 2 ≤ Real.exp (∑ i, t i ^ 2) := by
  have h1 : (prodC t σ).im ^ 2 ≤ Complex.normSq (prodC t σ) := by
    rw [Complex.normSq_apply]; nlinarith [mul_self_nonneg (prodC t σ).re]
  have h2 : Complex.normSq (prodC t σ) = ∏ i, (1 + t i ^ 2) := by
    unfold prodC
    rw [map_prod Complex.normSq]
    apply Finset.prod_congr rfl
    intro i _
    rw [normSq_one_add, mul_pow, sgn_sq, one_mul]
  have h3 : ∏ i, (1 + t i ^ 2) ≤ Real.exp (∑ i, t i ^ 2) := by
    rw [Real.exp_sum]
    apply prod_le_prod_aux
    · intro i _; nlinarith [sq_nonneg (t i)]
    · intro i _; linarith [Real.add_one_le_exp (t i ^ 2)]
  linarith

/-- The product device `P_σ(b)`: zero for `b = 0`, otherwise
`‖b‖ · Im ∏ (1 + i σ_i b_i/‖b‖)`. -/
noncomputable def P (b : Fin n → ℝ) (σ : Fin n → Bool) : ℝ :=
  if nrm b = 0 then 0 else nrm b * (prodC (fun i => b i / nrm b) σ).im

-- Scope: the bounded product device of Lemma `lift`. We prove E_σ[σ_j P_σ(b)] = b_j
-- and P_σ(b)² ≤ e‖b‖₂², i.e. |P_σ(b)| ≤ √e ‖b‖₂.
theorem product_device (b : Fin n → ℝ) :
    (∀ j, E (fun σ => sgn (σ j) * P b σ) = b j) ∧
    (∀ σ, P b σ ^ 2 ≤ Real.exp 1 * ∑ i, b i ^ 2) := by
  constructor
  · intro j
    simp only [E]
    by_cases h : nrm b = 0
    · have hS : ∑ i, b i ^ 2 ≤ 0 := Real.sqrt_eq_zero'.mp h
      have hbj : b j * b j = 0 := by
        have := Finset.single_le_sum (fun i _ => sq_nonneg (b i)) (Finset.mem_univ j)
        nlinarith [mul_self_nonneg (b j)]
      have hb : b j = 0 := mul_self_eq_zero.mp hbj
      simp only [P, if_pos h, mul_zero, Finset.sum_const_zero]
      rw [hb]
    · have h' : nrm b ≠ 0 := h
      have hsum := sum_sign_im (fun i => b i / nrm b) j
      have hP : ∀ σ, P b σ = nrm b * (prodC (fun i => b i / nrm b) σ).im := by
        intro σ; unfold P; exact if_neg h
      have h3 : nrm b * (b j / nrm b) = b j := by
        rw [← mul_div_assoc, mul_comm, mul_div_assoc, div_self h', mul_one]
      calc (1/2:ℝ) ^ n * ∑ σ : Fin n → Bool, sgn (σ j) * P b σ
          = (1/2:ℝ) ^ n * (nrm b * ∑ σ : Fin n → Bool,
              sgn (σ j) * (prodC (fun i => b i / nrm b) σ).im) := by
            congr 1
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro σ _
            rw [hP σ]; ring
        _ = (1/2:ℝ) ^ n * (nrm b * (2 ^ n * (b j / nrm b))) := by rw [hsum]
        _ = b j := by
            rw [show nrm b * (2 ^ n * (b j / nrm b)) = 2 ^ n * (nrm b * (b j / nrm b)) by ring,
              h3, ← mul_assoc, half_pow_mul, one_mul]
  · intro σ
    by_cases h : nrm b = 0
    · simp only [P, if_pos h]
      have h1 := Real.exp_pos 1
      have h2 : 0 ≤ ∑ i, b i ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg (b i))
      nlinarith [mul_nonneg h1.le h2]
    · have h' : nrm b ≠ 0 := h
      have hP : P b σ = nrm b * (prodC (fun i => b i / nrm b) σ).im := by
        unfold P; exact if_neg h
      have him : (prodC (fun i => b i / nrm b) σ).im ^ 2
          ≤ Real.exp (∑ i, (b i / nrm b) ^ 2) := im_sq_le _ σ
      rw [unit_sum b h'] at him
      rw [hP, mul_pow, ← nrm_sq b]
      calc nrm b ^ 2 * (prodC (fun i => b i / nrm b) σ).im ^ 2
          ≤ nrm b ^ 2 * Real.exp 1 := mul_le_mul_of_nonneg_left him (sq_nonneg _)
        _ = Real.exp 1 * nrm b ^ 2 := by ring

lemma abs_P_le (b : Fin n → ℝ) (σ : Fin n → Bool) :
    |P b σ| ≤ Real.sqrt (Real.exp 1) * nrm b := by
  rw [← Real.sqrt_sq_eq_abs, nrm, ← Real.sqrt_mul (Real.exp_pos 1).le]
  exact Real.sqrt_le_sqrt ((product_device b).2 σ)

/-! ### Cauchy–Schwarz and Minkowski for `nrm` -/

lemma cauchy_schwarz (a b : Fin n → ℝ) : |∑ i, a i * b i| ≤ nrm a * nrm b := by
  rw [← Real.sqrt_sq_eq_abs, nrm, nrm,
    ← Real.sqrt_mul (Finset.sum_nonneg (fun i _ => sq_nonneg (a i)))]
  exact Real.sqrt_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)

lemma nrm_sub_le (a b : Fin n → ℝ) : nrm (fun j => a j - b j) ≤ nrm a + nrm b := by
  have hA := nrm_sq a
  have hB := nrm_sq b
  have hc := cauchy_schwarz a b
  have ha0 := nrm_nonneg a
  have hb0 := nrm_nonneg b
  have hd0 := nrm_nonneg (fun j => a j - b j)
  have hexp : ∑ j, (a j - b j) ^ 2 = ∑ j, a j ^ 2 - 2 * ∑ j, a j * b j + ∑ j, b j ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _; ring
  have h2 : nrm (fun j => a j - b j) ^ 2 = ∑ j, (a j - b j) ^ 2 := nrm_sq _
  have hsq : nrm (fun j => a j - b j) ^ 2 ≤ (nrm a + nrm b) ^ 2 := by
    rw [h2, hexp, ← hA, ← hB]
    have := (abs_le.mp hc).1
    nlinarith
  nlinarith

/-! ### Tree lift -/

-- Scope: the lift of the root value and edge increments, summed down the tree.
-- `path x` is the set of edges (root included) from the root to `x`, and
-- `Ṽ(x) = ∑_{e ∈ path x} Δ e`. Then E_σ[σ H_σ] = Ṽ. If the increments obey
-- ‖Δ e‖ ≤ K·len e, then |H_σ(x) - H_σ(y)| ≤ √e·K·(tree distance), where the
-- distance is the total length of the symmetric-difference edges.
theorem tree_lift {T Ed : Type*} [DecidableEq Ed] (Δ : Ed → Fin n → ℝ) (len : Ed → ℝ)
    (K : ℝ) (path : T → Finset Ed) (hΔ : ∀ e, nrm (Δ e) ≤ K * len e) :
    (∀ x j, E (fun σ => sgn (σ j) * ∑ e ∈ path x, P (Δ e) σ) = ∑ e ∈ path x, Δ e j) ∧
    (∀ σ x y, |∑ e ∈ path x, P (Δ e) σ - ∑ e ∈ path y, P (Δ e) σ| ≤
      Real.sqrt (Real.exp 1) * K *
        (∑ e ∈ path x \ path y, len e + ∑ e ∈ path y \ path x, len e)) := by
  constructor
  · intro x j
    simp only [E]
    have h1 : ∑ σ : Fin n → Bool, sgn (σ j) * ∑ e ∈ path x, P (Δ e) σ
        = ∑ e ∈ path x, ∑ σ : Fin n → Bool, sgn (σ j) * P (Δ e) σ := by
      calc ∑ σ : Fin n → Bool, sgn (σ j) * ∑ e ∈ path x, P (Δ e) σ
          = ∑ σ : Fin n → Bool, ∑ e ∈ path x, sgn (σ j) * P (Δ e) σ := by
            apply Finset.sum_congr rfl; intro σ _; rw [Finset.mul_sum]
        _ = ∑ e ∈ path x, ∑ σ : Fin n → Bool, sgn (σ j) * P (Δ e) σ := Finset.sum_comm
    have h2 : ∀ e, ∑ σ : Fin n → Bool, sgn (σ j) * P (Δ e) σ = 2 ^ n * Δ e j := by
      intro e
      have := (product_device (Δ e)).1 j
      simp only [E] at this
      have hh := half_pow_mul n
      calc ∑ σ : Fin n → Bool, sgn (σ j) * P (Δ e) σ
          = (2 ^ n * (1/2:ℝ) ^ n) * ∑ σ : Fin n → Bool, sgn (σ j) * P (Δ e) σ := by
            rw [mul_comm ((2:ℝ) ^ n), hh, one_mul]
        _ = 2 ^ n * ((1/2:ℝ) ^ n * ∑ σ : Fin n → Bool, sgn (σ j) * P (Δ e) σ) := by ring
        _ = 2 ^ n * Δ e j := by rw [this]
    rw [h1, Finset.sum_congr rfl (fun e _ => h2 e), Finset.mul_sum]
    apply Finset.sum_congr rfl; intro e _
    rw [← mul_assoc, half_pow_mul, one_mul]
  · intro σ x y
    have bA : ∀ A : Finset Ed, |∑ e ∈ A, P (Δ e) σ| ≤
        Real.sqrt (Real.exp 1) * K * ∑ e ∈ A, len e := by
      intro A
      calc |∑ e ∈ A, P (Δ e) σ| ≤ ∑ e ∈ A, |P (Δ e) σ| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ e ∈ A, Real.sqrt (Real.exp 1) * (K * len e) :=
            Finset.sum_le_sum (fun e _ => le_trans (abs_P_le _ _)
              (mul_le_mul_of_nonneg_left (hΔ e) (Real.sqrt_nonneg _)))
        _ = Real.sqrt (Real.exp 1) * K * ∑ e ∈ A, len e := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro e _; ring
    have hx : ∑ e ∈ path x \ (path x ∩ path y), P (Δ e) σ
        + ∑ e ∈ path x ∩ path y, P (Δ e) σ = ∑ e ∈ path x, P (Δ e) σ :=
      Finset.sum_sdiff (fun e he => (Finset.mem_inter.mp he).1)
    have hy : ∑ e ∈ path y \ (path x ∩ path y), P (Δ e) σ
        + ∑ e ∈ path x ∩ path y, P (Δ e) σ = ∑ e ∈ path y, P (Δ e) σ :=
      Finset.sum_sdiff (fun e he => (Finset.mem_inter.mp he).2)
    have hs1 : path x \ (path x ∩ path y) = path x \ path y := by
      ext e; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
    have hs2 : path y \ (path x ∩ path y) = path y \ path x := by
      ext e; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
    rw [hs1] at hx
    rw [hs2] at hy
    have b1 := abs_le.mp (bA (path x \ path y))
    have b2 := abs_le.mp (bA (path y \ path x))
    rw [mul_add, abs_le]
    constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]

/-! ### The lift bound (liftbound) -/

-- Scope: estimate (liftbound) of Lemma `lift`. External inputs are hypotheses:
-- `hV` (extension lemma + metric comparison: ‖V - Ṽ‖₂ ≤ C₁ on T),
-- `hH` (E_σ[σ H_σ] = Ṽ, supplied by `tree_lift`), and
-- `hG` (the inf-convolution G_σ changes values by at most C₂).
-- Bessel and Minkowski are proved here.
theorem lift_bound {T : Type*} (V Vt : T → Fin n → ℝ) (H G : (Fin n → Bool) → T → ℝ)
    (C1 C2 : ℝ)
    (hV : ∀ x, nrm (fun j => V x j - Vt x j) ≤ C1)
    (hH : ∀ x j, E (fun σ => sgn (σ j) * H σ x) = Vt x j)
    (hG : ∀ σ x, |G σ x - H σ x| ≤ C2) (x : T) :
    nrm (fun j => V x j - E (fun σ => sgn (σ j) * G σ x)) ≤ C1 + C2 := by
  have hC2 : 0 ≤ C2 := le_trans (abs_nonneg _) (hG (fun _ => true) x)
  have hD : ∑ σ : Fin n → Bool, (G σ x - H σ x) ^ 2 ≤ C2 ^ 2 * 2 ^ n := by
    rw [← card_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro σ _
    have h := abs_le.mp (hG σ x)
    have hp : 0 ≤ (C2 - (G σ x - H σ x)) * (C2 + (G σ x - H σ x)) :=
      mul_nonneg (by linarith [h.2]) (by linarith [h.1])
    nlinarith [hp]
  have hw2 : nrm (fun j => E (fun σ => sgn (σ j) * (G σ x - H σ x))) ^ 2 ≤ C2 ^ 2 := by
    have h1 : nrm (fun j => E (fun σ => sgn (σ j) * (G σ x - H σ x))) ^ 2
        ≤ E (fun σ => (G σ x - H σ x) ^ 2) := bessel_E (fun σ => G σ x - H σ x)
    have h2 : E (fun σ => (G σ x - H σ x) ^ 2) ≤ C2 ^ 2 := by
      simp only [E]
      calc (1/2:ℝ) ^ n * ∑ σ : Fin n → Bool, (G σ x - H σ x) ^ 2
          ≤ (1/2:ℝ) ^ n * (C2 ^ 2 * 2 ^ n) :=
            mul_le_mul_of_nonneg_left hD (pow_nonneg (by norm_num) n)
        _ = C2 ^ 2 := by
            rw [show (1/2:ℝ) ^ n * (C2 ^ 2 * 2 ^ n) = ((1/2:ℝ) ^ n * 2 ^ n) * C2 ^ 2 by ring,
              half_pow_mul, one_mul]
    linarith
  have hw : nrm (fun j => E (fun σ => sgn (σ j) * (G σ x - H σ x))) ≤ C2 := by
    have h0 := nrm_nonneg (fun j => E (fun σ => sgn (σ j) * (G σ x - H σ x)))
    nlinarith
  have heq : (fun j => V x j - E (fun σ => sgn (σ j) * G σ x))
      = (fun j => (V x j - Vt x j) - E (fun σ => sgn (σ j) * (G σ x - H σ x))) := by
    funext j
    rw [← hH x j]
    simp only [E]
    rw [show ∑ σ : Fin n → Bool, sgn (σ j) * (G σ x - H σ x)
        = ∑ σ : Fin n → Bool, sgn (σ j) * G σ x - ∑ σ : Fin n → Bool, sgn (σ j) * H σ x by
      rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro σ _; ring]
    ring
  rw [heq]
  exact le_trans (nrm_sub_le (fun j => V x j - Vt x j)
    (fun j => E (fun σ => sgn (σ j) * (G σ x - H σ x)))) (add_le_add (hV x) hw)

/-! ### Level-set comparison in the tree metric -/

lemma sqrt_add_bounds (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b ∧
    Real.sqrt a + Real.sqrt b ≤ Real.sqrt 2 * Real.sqrt (a + b) := by
  have sa := Real.sq_sqrt ha
  have sb := Real.sq_sqrt hb
  have na := Real.sqrt_nonneg a
  have nb := Real.sqrt_nonneg b
  have hrep : Real.sqrt a + Real.sqrt b = Real.sqrt ((Real.sqrt a + Real.sqrt b) ^ 2) :=
    (Real.sqrt_sq (by linarith)).symm
  constructor
  · rw [hrep]
    apply Real.sqrt_le_sqrt
    nlinarith [mul_nonneg na nb]
  · rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2), hrep]
    apply Real.sqrt_le_sqrt
    nlinarith [sq_nonneg (Real.sqrt a - Real.sqrt b)]

-- Scope: the level-set comparison L ≤ W ≤ √2·L behind the tree metric bounds.
-- Level `k` has height increment `d k` and branch masses `mx k`, `my k`.
-- W integrates √mx + √my. L integrates √(mx + my), the level-set mass of h_y - h_x;
-- equating that mass to mx + my is the ultrametric disjointness, used as the
-- modelling input.
theorem level_comparison {m : ℕ} (d mx my : Fin m → ℝ) (hd : ∀ k, 0 ≤ d k)
    (hx : ∀ k, 0 ≤ mx k) (hy : ∀ k, 0 ≤ my k) :
    ∑ k, d k * Real.sqrt (mx k + my k) ≤ ∑ k, d k * (Real.sqrt (mx k) + Real.sqrt (my k)) ∧
    ∑ k, d k * (Real.sqrt (mx k) + Real.sqrt (my k))
      ≤ Real.sqrt 2 * ∑ k, d k * Real.sqrt (mx k + my k) := by
  constructor
  · apply Finset.sum_le_sum
    intro k _
    exact mul_le_mul_of_nonneg_left (sqrt_add_bounds _ _ (hx k) (hy k)).1 (hd k)
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    calc d k * (Real.sqrt (mx k) + Real.sqrt (my k))
        ≤ d k * (Real.sqrt 2 * Real.sqrt (mx k + my k)) :=
          mul_le_mul_of_nonneg_left (sqrt_add_bounds _ _ (hx k) (hy k)).2 (hd k)
      _ = Real.sqrt 2 * (d k * Real.sqrt (mx k + my k)) := by ring

/-! ### Cotype assembly -/

-- Scope: the pairing step in Proposition `cot`. We pair (liftbound) with (λ_i(x))_i and
-- sum over x:
-- ∑_x ∑_i V_i(x) λ_i(x) ≤ E_σ ∑_x G_σ(x) Z_σ(x) + C ∑_x ‖λ(x)‖₂,
-- where Z_σ = ∑_i σ_i λ_i.
theorem cotype_pairing {X : Type*} [Fintype X] (V : X → Fin n → ℝ) (lam : Fin n → X → ℝ)
    (G : (Fin n → Bool) → X → ℝ) (C : ℝ)
    (hlift : ∀ x, nrm (fun i => V x i - E (fun σ => sgn (σ i) * G σ x)) ≤ C) :
    ∑ x, ∑ i, V x i * lam i x ≤
      E (fun σ => ∑ x, G σ x * ∑ i, sgn (σ i) * lam i x) + C * ∑ x, nrm (fun i => lam i x) := by
  have hpt : ∀ x, ∑ i, V x i * lam i x ≤
      (1/2:ℝ) ^ n * ∑ σ : Fin n → Bool, G σ x * ∑ i, sgn (σ i) * lam i x
        + C * nrm (fun i => lam i x) := by
    intro x
    have hE : ∑ i, E (fun σ => sgn (σ i) * G σ x) * lam i x
        = (1/2:ℝ) ^ n * ∑ σ : Fin n → Bool, G σ x * ∑ i, sgn (σ i) * lam i x := by
      simp only [E]
      calc ∑ i, (1/2:ℝ) ^ n * (∑ σ : Fin n → Bool, sgn (σ i) * G σ x) * lam i x
          = ∑ i, ∑ σ : Fin n → Bool, (1/2:ℝ) ^ n * (G σ x * (sgn (σ i) * lam i x)) := by
            apply Finset.sum_congr rfl; intro i _
            rw [Finset.mul_sum, Finset.sum_mul]
            apply Finset.sum_congr rfl; intro σ _; ring
        _ = ∑ σ : Fin n → Bool, ∑ i, (1/2:ℝ) ^ n * (G σ x * (sgn (σ i) * lam i x)) :=
            Finset.sum_comm
        _ = (1/2:ℝ) ^ n * ∑ σ : Fin n → Bool, G σ x * ∑ i, sgn (σ i) * lam i x := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro σ _
            rw [Finset.mul_sum, Finset.mul_sum]
    have hcs : |∑ i, (V x i - E (fun σ => sgn (σ i) * G σ x)) * lam i x|
        ≤ nrm (fun i => V x i - E (fun σ => sgn (σ i) * G σ x)) * nrm (fun i => lam i x) :=
      cauchy_schwarz _ _
    have hsplit : ∑ i, V x i * lam i x
        = ∑ i, (V x i - E (fun σ => sgn (σ i) * G σ x)) * lam i x
          + ∑ i, E (fun σ => sgn (σ i) * G σ x) * lam i x := by
      rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro i _; ring
    have h2 : nrm (fun i => V x i - E (fun σ => sgn (σ i) * G σ x)) * nrm (fun i => lam i x)
        ≤ C * nrm (fun i => lam i x) :=
      mul_le_mul_of_nonneg_right (hlift x) (nrm_nonneg _)
    have h3 := (abs_le.mp hcs).2
    linarith [hsplit, hE, h2, h3]
  calc ∑ x, ∑ i, V x i * lam i x
      ≤ ∑ x, ((1/2:ℝ) ^ n * ∑ σ : Fin n → Bool, G σ x * ∑ i, sgn (σ i) * lam i x
          + C * nrm (fun i => lam i x)) := Finset.sum_le_sum (fun x _ => hpt x)
    _ = (1/2:ℝ) ^ n * ∑ σ : Fin n → Bool, ∑ x, G σ x * ∑ i, sgn (σ i) * lam i x
          + C * ∑ x, nrm (fun i => lam i x) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
    _ = E (fun σ => ∑ x, G σ x * ∑ i, sgn (σ i) * lam i x)
          + C * ∑ x, nrm (fun i => lam i x) := rfl

lemma sup_weights (a : Fin n → ℝ) (M : ℝ) (hM : 0 ≤ M) (ha : ∀ i, 0 ≤ a i)
    (h : ∀ θ : Fin n → ℝ, (∀ i, 0 ≤ θ i) → ∑ i, θ i ^ 2 = 1 → ∑ i, θ i * a i ≤ M) :
    nrm a ≤ M := by
  by_cases h0 : nrm a = 0
  · rw [h0]; exact hM
  · have hpos : 0 < nrm a := lt_of_le_of_ne (nrm_nonneg a) (Ne.symm h0)
    have h1 : ∑ i, a i / nrm a * a i ≤ M :=
      h (fun i => a i / nrm a) (fun i => div_nonneg (ha i) hpos.le) (unit_sum a h0)
    have e1 : ∑ i, a i / nrm a * a i = (∑ i, a i ^ 2) * (nrm a)⁻¹ := by
      rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _; ring
    have h2 : ∑ i, a i / nrm a * a i = nrm a := by
      rw [e1, ← nrm_sq a, sq, mul_assoc, mul_inv_cancel₀ h0, mul_one]
    linarith

-- Scope: the uniform first-moment cotype-2 bound of Proposition `cot`, at the level of
-- fixed tests f_i and fixed measures λ_i on a finite set X. EN stands for E N(Z).
-- External hypotheses:
--  * `hKh`: the scalar Khintchine bound ∑_x ‖λ(x)‖₂ ≤ K·E N(Z), i.e. \eqref{kh};
--  * `hLift`: for every nonnegative unit weight θ, Lemma `lift` produces G_σ with
--    (liftbound) for V = (θ_i f_i)_i, and the Lipschitz tests pair with Z at most
--    CL·E N(Z) (definition of N₀).
-- Conclusion: (∑_i ⟨f_i, λ_i⟩²)^{1/2} ≤ (CL + C K)·E N(Z), the supremum over weights.
theorem cotype_bound {X : Type*} [Fintype X] (f lam : Fin n → X → ℝ) (EN C CL K : ℝ)
    (hC : 0 ≤ C) (hCL : 0 ≤ CL) (hK : 0 ≤ K) (hEN : 0 ≤ EN)
    (hpos : ∀ i, 0 ≤ ∑ x, f i x * lam i x)
    (hKh : ∑ x, nrm (fun i => lam i x) ≤ K * EN)
    (hLift : ∀ θ : Fin n → ℝ, (∀ i, 0 ≤ θ i) → ∑ i, θ i ^ 2 = 1 →
      ∃ G : (Fin n → Bool) → X → ℝ,
        (∀ x, nrm (fun i => θ i * f i x - E (fun σ => sgn (σ i) * G σ x)) ≤ C) ∧
        E (fun σ => ∑ x, G σ x * ∑ i, sgn (σ i) * lam i x) ≤ CL * EN) :
    nrm (fun i => ∑ x, f i x * lam i x) ≤ (CL + C * K) * EN := by
  have hM : 0 ≤ (CL + C * K) * EN := mul_nonneg (add_nonneg hCL (mul_nonneg hC hK)) hEN
  refine sup_weights (fun i => ∑ x, f i x * lam i x) _ hM hpos ?_
  intro θ hθ hθ1
  obtain ⟨G, hG1, hG2⟩ := hLift θ hθ hθ1
  have hp : ∑ x, ∑ i, θ i * f i x * lam i x ≤
      E (fun σ => ∑ x, G σ x * ∑ i, sgn (σ i) * lam i x)
        + C * ∑ x, nrm (fun i => lam i x) :=
    cotype_pairing (fun x i => θ i * f i x) lam G C hG1
  have hswap : ∑ i, θ i * ∑ x, f i x * lam i x = ∑ x, ∑ i, θ i * f i x * lam i x := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro x _; ring
  have hCK : C * ∑ x, nrm (fun i => lam i x) ≤ C * (K * EN) :=
    mul_le_mul_of_nonneg_left hKh hC
  show ∑ i, θ i * ∑ x, f i x * lam i x ≤ (CL + C * K) * EN
  linarith [hp, hswap, hG2, hCK]

end MQLift

#print axioms MQLift.product_device
#print axioms MQLift.bessel_E
#print axioms MQLift.tree_lift
#print axioms MQLift.lift_bound
#print axioms MQLift.level_comparison
#print axioms MQLift.cotype_pairing
#print axioms MQLift.cotype_bound
