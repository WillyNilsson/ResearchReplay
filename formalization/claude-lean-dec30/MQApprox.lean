/-
MQApprox: the scalar L₂ contraction rate of the signed mixture `A_t`
on an orthogonal degree decomposition.

Manuscript statement, from "Approximation by positive retention rates", display
(arc:herror). Fix an integer `r ≥ 1`. Choose real weights `c_1, …, c_r` with
`∑ c_j = 1` and `∑ c_j j^{-l} = 0` for `1 ≤ l < r`, and put
`A_t = ∑_j c_j R_{t/j}`. On scalar L₂,
  ‖A_t − R_0‖ ≤ C_r t^r   and   ‖R_0‖ ≤ 1.
The reason given is that `R_s` acts by eigenvalue `s^l` on the degree-`l` piece
of an orthogonal decomposition. Hence `A_t − R_0` acts by
`∑_j c_j (t/j)^l − 0^l` on that piece.

Formalized here, in an arbitrary real inner product space `E`:
* `specOp D x μ = ∑_{l∈D} μ_l • x_l`. This is the action on `v = ∑_{l∈D} x_l`
  of the operator with eigenvalue `μ_l` on the `l`-th piece of a pairwise
  orthogonal decomposition `(x_l)`.
* `norm_sq_sum_smul_orth`: Pythagoras, `‖∑ a_l x_l‖² = ∑ a_l² ‖x_l‖²`.
* `specOp_norm_le`: if `|μ_l| ≤ K` then `‖specOp D x μ‖ ≤ K ‖v‖`.
* `mixture_eq_signed_sum`: the mixture operator equals the signed sum
  `∑_y w_y • R_{t y}` of retention operators.
* `R0_contraction`: `‖R_0 v‖ ≤ ‖v‖`.
* `mixture_contraction` (main result). Assume the nodes lie in `(0,1]` and the
  weights satisfy the cancellation conditions. Then for `0 ≤ t ≤ 1`,
  `‖A_t v − R_0 v‖ ≤ (∑|w|) t^{card S} ‖v‖`.
  It uses `MQCancellation.cancellation_bound` for the eigenvalues.
* `recip_nodes_card`, `recip_nodes_mem`: the reciprocal nodes `{1/j : 1 ≤ j ≤ r}`
  have card `r` and lie in `(0,1]`.
* `herror_reciprocal` (main result). For every `r ≥ 1` there are weights `w` on
  the reciprocal nodes with `∑ w = 1` and a constant `C ≥ 0` such that
  `‖A_t v − R_0 v‖ ≤ C t^r ‖v‖`. This holds for all `t ∈ [0,1]`, all orthogonal
  decompositions and all Hilbert spaces. It uses
  `MQCancellation.exists_cancelling_weights`.
* `dyadic_difference`: `‖A_t v − A_{t/2} v‖ ≤ 2 C t^r ‖v‖`. This is the Hilbert
  half of the proof of Lemma arc:approx.

Remaining (not formalized):
* identifying the concrete masks `R_t` with operators that are diagonal on a
  tensorized degree decomposition (MQNoise gives the group-level eigenvalues);
* the exterior masks, the averaging/lifting contractions and the conditioning;
* the complex interpolation step and the dyadic summation giving
  `‖A_t − R_0‖ ≤ C t^ν` on `L₂(T;E_m)`.
-/
import MQCancellation
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MQApprox

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Operator acting by eigenvalue `μ l` on the `l`-th orthogonal piece `x l`. -/
def specOp (D : Finset ℕ) (x : ℕ → E) (μ : ℕ → ℝ) : E :=
  ∑ l ∈ D, μ l • x l

/-- Eigenvalue of the signed mixture `∑_y w y R_{t y}` on degree `l`. -/
def mixEig (S : Finset ℝ) (w : ℝ → ℝ) (t : ℝ) (l : ℕ) : ℝ :=
  ∑ y ∈ S, w y * (t * y) ^ l

theorem norm_sq_sum_smul_orth (D : Finset ℕ) (x : ℕ → E) (a : ℕ → ℝ)
    (horth : ∀ k ∈ D, ∀ l ∈ D, k ≠ l → ⟪x k, x l⟫ = 0) :
    ‖∑ l ∈ D, a l • x l‖ ^ 2 = ∑ l ∈ D, a l ^ 2 * ‖x l‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  rw [inner_sum, Finset.sum_eq_single k]
  · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  · intro l hl hlk
    rw [real_inner_smul_left, real_inner_smul_right, horth k hk l hl (Ne.symm hlk)]
    ring
  · intro hk'
    exact absurd hk hk'

theorem specOp_sub (D : Finset ℕ) (x : ℕ → E) (μ ν : ℕ → ℝ) :
    specOp D x μ - specOp D x ν = specOp D x (fun l => μ l - ν l) := by
  unfold specOp
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun l _ => (sub_smul _ _ _).symm)

theorem specOp_norm_le (D : Finset ℕ) (x : ℕ → E)
    (horth : ∀ k ∈ D, ∀ l ∈ D, k ≠ l → ⟪x k, x l⟫ = 0)
    (μ : ℕ → ℝ) (K : ℝ) (hK : 0 ≤ K) (hμ : ∀ l ∈ D, |μ l| ≤ K) :
    ‖specOp D x μ‖ ≤ K * ‖∑ l ∈ D, x l‖ := by
  have h1 : ‖specOp D x μ‖ ^ 2 = ∑ l ∈ D, μ l ^ 2 * ‖x l‖ ^ 2 :=
    norm_sq_sum_smul_orth D x μ horth
  have h2 : ‖∑ l ∈ D, x l‖ ^ 2 = ∑ l ∈ D, ‖x l‖ ^ 2 := by
    have h := norm_sq_sum_smul_orth D x (fun _ => (1:ℝ)) horth
    simp only [one_smul, one_pow, one_mul] at h
    exact h
  have h3 : ∑ l ∈ D, μ l ^ 2 * ‖x l‖ ^ 2 ≤ ∑ l ∈ D, K ^ 2 * ‖x l‖ ^ 2 := by
    apply Finset.sum_le_sum
    intro l hl
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [← sq_abs]
    exact MQCancellation.pow_le_pow_of_base (abs_nonneg _) (hμ l hl) 2
  have h4 : ∑ l ∈ D, K ^ 2 * ‖x l‖ ^ 2 = (K * ‖∑ l ∈ D, x l‖) ^ 2 := by
    rw [mul_pow, h2, Finset.mul_sum]
  have hsq : ‖specOp D x μ‖ ^ 2 ≤ (K * ‖∑ l ∈ D, x l‖) ^ 2 := by
    rw [h1, ← h4]; exact h3
  have ha : 0 ≤ ‖specOp D x μ‖ := norm_nonneg _
  have hb : 0 ≤ K * ‖∑ l ∈ D, x l‖ := mul_nonneg hK (norm_nonneg _)
  nlinarith [hsq, ha, hb]

/-- The mixture is the signed sum of retention operators `R_{t y}`. -/
theorem mixture_eq_signed_sum (D : Finset ℕ) (x : ℕ → E) (S : Finset ℝ)
    (w : ℝ → ℝ) (t : ℝ) :
    specOp D x (mixEig S w t) = ∑ y ∈ S, w y • specOp D x (fun l => (t * y) ^ l) := by
  unfold specOp mixEig
  simp only [Finset.sum_smul, Finset.smul_sum, smul_smul]
  exact Finset.sum_comm

theorem zero_pow_eq_ite (l : ℕ) : (0:ℝ) ^ l = if l = 0 then 1 else 0 := by
  cases l with
  | zero => simp
  | succ n => simp

/-- `R_0` (eigenvalue `0^l`) is a contraction. -/
theorem R0_contraction (D : Finset ℕ) (x : ℕ → E)
    (horth : ∀ k ∈ D, ∀ l ∈ D, k ≠ l → ⟪x k, x l⟫ = 0) :
    ‖specOp D x (fun l => (0:ℝ) ^ l)‖ ≤ 1 * ‖∑ l ∈ D, x l‖ := by
  apply specOp_norm_le D x horth _ 1 zero_le_one
  intro l _
  show |(0:ℝ) ^ l| ≤ 1
  cases l with
  | zero => simp
  | succ n => simp

/-- Main result: scalar L₂ contraction rate of the signed mixture. -/
theorem mixture_contraction (D : Finset ℕ) (x : ℕ → E)
    (horth : ∀ k ∈ D, ∀ l ∈ D, k ≠ l → ⟪x k, x l⟫ = 0)
    (S : Finset ℝ) (w : ℝ → ℝ)
    (hpos : ∀ y ∈ S, 0 < y ∧ y ≤ 1)
    (hw0 : ∑ y ∈ S, w y = 1)
    (hwl : ∀ l : ℕ, 1 ≤ l → l < S.card → ∑ y ∈ S, w y * y ^ l = 0)
    {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    ‖specOp D x (mixEig S w t) - specOp D x (fun l => (0:ℝ) ^ l)‖
      ≤ (∑ y ∈ S, |w y|) * t ^ S.card * ‖∑ l ∈ D, x l‖ := by
  rw [specOp_sub]
  apply specOp_norm_le D x horth _ _
    (mul_nonneg (Finset.sum_nonneg (fun y _ => abs_nonneg (w y))) (pow_nonneg h0 _))
  intro l _
  show |mixEig S w t l - (0:ℝ) ^ l| ≤ (∑ y ∈ S, |w y|) * t ^ S.card
  rw [zero_pow_eq_ite l]
  exact MQCancellation.cancellation_bound S w hpos hw0 hwl h0 h1 l

/-- Reciprocal nodes `{1/j : 1 ≤ j ≤ r}`. -/
noncomputable def recipNodes (r : ℕ) : Finset ℝ :=
  (Finset.Icc 1 r).image (fun j : ℕ => (1:ℝ) / (j:ℝ))

theorem recip_nodes_card (r : ℕ) : (recipNodes r).card = r := by
  unfold recipNodes
  rw [Finset.card_image_of_injOn]
  · simp
  · intro a _ b _ h
    have h' : (1:ℝ) / (a:ℝ) = 1 / (b:ℝ) := h
    have h2 : (a:ℝ) = b := by
      rw [← one_div_one_div (a:ℝ), h', one_div_one_div]
    exact_mod_cast h2

theorem recip_nodes_mem (r : ℕ) : ∀ y ∈ recipNodes r, 0 < y ∧ y ≤ 1 := by
  intro y hy
  unfold recipNodes at hy
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
  have hj1 : (1:ℝ) ≤ (j:ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
  have hjpos : (0:ℝ) < (j:ℝ) := by linarith
  have hpos : (0:ℝ) < 1 / (j:ℝ) := one_div_pos.mpr hjpos
  have hm : (1 / (j:ℝ)) * (j:ℝ) = 1 := one_div_mul_cancel (ne_of_gt hjpos)
  refine ⟨hpos, ?_⟩
  nlinarith [hm, hpos, hj1]

theorem recip_nodes_nonempty {r : ℕ} (hr : 1 ≤ r) : (recipNodes r).Nonempty :=
  ⟨_, Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨le_refl 1, hr⟩)⟩

/-- (arc:herror) with reciprocal nodes: `‖A_t − R_0‖ ≤ C_r t^r`, uniformly. -/
theorem herror_reciprocal (r : ℕ) (hr : 1 ≤ r) :
    ∃ w : ℝ → ℝ, ∑ y ∈ recipNodes r, w y = 1 ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ (D : Finset ℕ) (x : ℕ → E),
        (∀ k ∈ D, ∀ l ∈ D, k ≠ l → ⟪x k, x l⟫ = 0) →
        ‖specOp D x (mixEig (recipNodes r) w t) - specOp D x (fun l => (0:ℝ) ^ l)‖
          ≤ C * t ^ r * ‖∑ l ∈ D, x l‖ := by
  obtain ⟨w, hw0, hwl⟩ :=
    MQCancellation.exists_cancelling_weights (recipNodes r) (recip_nodes_nonempty hr)
  refine ⟨w, hw0, ∑ y ∈ recipNodes r, |w y|,
    Finset.sum_nonneg (fun y _ => abs_nonneg (w y)), ?_⟩
  intro t h0 h1 D x horth
  have h := mixture_contraction D x horth (recipNodes r) w (recip_nodes_mem r)
    hw0 hwl h0 h1
  rw [recip_nodes_card] at h
  exact h

/-- Hilbert half of Lemma arc:approx: `‖A_t − A_{t/2}‖ ≤ 2 C t^{card S}`. -/
theorem dyadic_difference (D : Finset ℕ) (x : ℕ → E)
    (horth : ∀ k ∈ D, ∀ l ∈ D, k ≠ l → ⟪x k, x l⟫ = 0)
    (S : Finset ℝ) (w : ℝ → ℝ)
    (hpos : ∀ y ∈ S, 0 < y ∧ y ≤ 1)
    (hw0 : ∑ y ∈ S, w y = 1)
    (hwl : ∀ l : ℕ, 1 ≤ l → l < S.card → ∑ y ∈ S, w y * y ^ l = 0)
    {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    ‖specOp D x (mixEig S w t) - specOp D x (mixEig S w (t / 2))‖
      ≤ 2 * (∑ y ∈ S, |w y|) * t ^ S.card * ‖∑ l ∈ D, x l‖ := by
  rw [← sub_sub_sub_cancel_right (specOp D x (mixEig S w t))
    (specOp D x (mixEig S w (t / 2))) (specOp D x (fun l => (0:ℝ) ^ l))]
  refine le_trans (norm_sub_le _ _) ?_
  have ha := mixture_contraction D x horth S w hpos hw0 hwl h0 h1
  have hb := mixture_contraction D x horth S w hpos hw0 hwl
    (t := t / 2) (by linarith) (by linarith)
  have h3 : (t / 2) ^ S.card ≤ t ^ S.card :=
    MQCancellation.pow_le_pow_of_base (by linarith) (by linarith) _
  have hK : 0 ≤ ∑ y ∈ S, |w y| := Finset.sum_nonneg (fun y _ => abs_nonneg (w y))
  have hN : 0 ≤ ‖∑ l ∈ D, x l‖ := norm_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left h3 (mul_nonneg hK hN)]

end MQApprox

#print axioms MQApprox.norm_sq_sum_smul_orth
#print axioms MQApprox.specOp_sub
#print axioms MQApprox.specOp_norm_le
#print axioms MQApprox.mixture_eq_signed_sum
#print axioms MQApprox.R0_contraction
#print axioms MQApprox.mixture_contraction
#print axioms MQApprox.recip_nodes_card
#print axioms MQApprox.recip_nodes_mem
#print axioms MQApprox.herror_reciprocal
#print axioms MQApprox.dyadic_difference
