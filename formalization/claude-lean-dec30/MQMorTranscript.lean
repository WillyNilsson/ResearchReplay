import MQFlat
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
  Module MQMorTranscript.

  This module works with the weighted permutation `MQFlat.wperm π a` on a
  finite coordinate set `ι`, where `(W v)(π γ) = a γ * v γ`. It proves:

  * `wperm_sq_bound_iff`: the sharp norm statement in squared form. For
    `K ≥ 0`, `∑ (W x)² ≤ K² ∑ x²` holds for all `x` iff `|a γ| ≤ K` for all `γ`.
  * `wpermMatrix_transpose`: the transposed matrix of `W` is the matrix of the
    weighted permutation with permutation `π⁻¹` and weights `a ∘ π⁻¹`.
  * `wperm_transpose_apply` and `wperm_adjoint`: the adjoint inner product
    identity `⟨y, W x⟩ = ⟨Wᵀ y, x⟩`.
  * `reverse_pairing_bound`: the overlap test in the reverse orientation.
    It is derived by reindexing the overlap and applying
    `MQFlat.weighted_perm_pairing_bound` to `Wᵀ`.
  * `pairing_bound_both_orders`: both ordered comparisons together.
-/

namespace MQMorTranscript

open Finset MQFlat

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- Squared mass of `W x`, written in pulled-back coordinates. -/
theorem sum_sq_wperm (π : Equiv.Perm ι) (a x : ι → ℝ) :
    ∑ δ, wperm π a x δ ^ 2 = ∑ γ, (a γ * x γ) ^ 2 := by
  calc ∑ δ, wperm π a x δ ^ 2 = ∑ γ, wperm π a x (π γ) ^ 2 :=
        (Equiv.sum_comp π (fun δ => wperm π a x δ ^ 2)).symm
    _ = ∑ γ, (a γ * x γ) ^ 2 := by
        refine Finset.sum_congr rfl (fun γ _ => ?_)
        simp only [wperm, Equiv.symm_apply_apply]

-- Scope: sharp operator norm of a real weighted permutation on finite
-- coordinates, stated in squared form together with its converse.
theorem wperm_sq_bound_iff (π : Equiv.Perm ι) (a : ι → ℝ) (K : ℝ) (hK : 0 ≤ K) :
    (∀ x : ι → ℝ, ∑ δ, wperm π a x δ ^ 2 ≤ K ^ 2 * ∑ γ, x γ ^ 2) ↔
      ∀ γ, |a γ| ≤ K := by
  constructor
  · intro h γ
    let x : ι → ℝ := fun δ => if δ = γ then 1 else 0
    have h1 := h x
    rw [sum_sq_wperm] at h1
    have e1 : ∑ γ', (a γ' * x γ') ^ 2 = a γ ^ 2 := by
      rw [Finset.sum_eq_single γ]
      · simp [x]
      · intro b _ hb
        simp [x, hb]
      · intro hγ
        exact absurd (Finset.mem_univ γ) hγ
    have e2 : ∑ γ', x γ' ^ 2 = 1 := by
      rw [Finset.sum_eq_single γ]
      · simp [x]
      · intro b _ hb
        simp [x, hb]
      · intro hγ
        exact absurd (Finset.mem_univ γ) hγ
    rw [e1, e2, mul_one] at h1
    by_contra hc
    have hc' : K < |a γ| := not_le.mp hc
    nlinarith [sq_abs (a γ), abs_nonneg (a γ), mul_self_lt_mul_self hK hc']
  · intro ha x
    rw [sum_sq_wperm, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro γ _
    have hk : a γ ^ 2 ≤ K ^ 2 := by
      have e1 := ha γ
      have e2 := abs_nonneg (a γ)
      have e3 := sq_abs (a γ)
      nlinarith
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right hk (sq_nonneg _)

/-- Matrix of the weighted permutation: entry `(δ, γ)` is `a γ` if `δ = π γ`. -/
def wpermMatrix (π : Equiv.Perm ι) (a : ι → ℝ) : ι → ι → ℝ :=
  fun δ γ => if δ = π γ then a γ else 0

theorem wperm_eq_matrix (π : Equiv.Perm ι) (a v : ι → ℝ) (δ : ι) :
    wperm π a v δ = ∑ γ, wpermMatrix π a δ γ * v γ := by
  rw [Finset.sum_eq_single (π.symm δ)]
  · simp [wpermMatrix, wperm]
  · intro b _ hb
    have hne : δ ≠ π b := by
      intro h
      apply hb
      rw [h, Equiv.symm_apply_apply]
    simp [wpermMatrix, hne]
  · intro h
    exact absurd (Finset.mem_univ _) h

omit [Fintype ι] in
-- Scope: the transpose of a weighted permutation matrix is the weighted
-- permutation matrix with the inverse permutation and weights `a ∘ π⁻¹`.
theorem wpermMatrix_transpose (π : Equiv.Perm ι) (a : ι → ℝ) (δ γ : ι) :
    wpermMatrix π.symm (fun δ => a (π.symm δ)) γ δ = wpermMatrix π a δ γ := by
  by_cases h : δ = π γ
  · subst h
    simp [wpermMatrix]
  · have h' : γ ≠ π.symm δ := by
      intro h'
      apply h
      rw [h', Equiv.apply_symm_apply]
    simp [wpermMatrix, h, h']

/-- The transpose of `W` acts as the weighted permutation `wperm π⁻¹ (a ∘ π⁻¹)`. -/
theorem wperm_transpose_apply (π : Equiv.Perm ι) (a y : ι → ℝ) (γ : ι) :
    ∑ δ, wpermMatrix π a δ γ * y δ = wperm π.symm (fun δ => a (π.symm δ)) y γ := by
  rw [Finset.sum_eq_single (π γ)]
  · simp [wpermMatrix, wperm]
  · intro b _ hb
    simp [wpermMatrix, hb]
  · intro h
    exact absurd (Finset.mem_univ _) h

omit [DecidableEq ι] in
-- Scope: the adjoint inner product identity `⟨y, W x⟩ = ⟨Wᵀ y, x⟩`.
theorem wperm_adjoint (π : Equiv.Perm ι) (a x y : ι → ℝ) :
    ∑ δ, y δ * wperm π a x δ =
      ∑ γ, wperm π.symm (fun δ => a (π.symm δ)) y γ * x γ := by
  calc ∑ δ, y δ * wperm π a x δ = ∑ γ, y (π γ) * wperm π a x (π γ) :=
        (Equiv.sum_comp π (fun δ => y δ * wperm π a x δ)).symm
    _ = ∑ γ, wperm π.symm (fun δ => a (π.symm δ)) y γ * x γ := by
        refine Finset.sum_congr rfl (fun γ _ => ?_)
        simp only [wperm, Equiv.symm_apply_apply, Equiv.symm_symm]
        ring

-- Scope: the overlap test in the reverse orientation `⟨F', Wᵀ F⟩`. The
-- overlap hypothesis is the original one; it is reindexed internally.
theorem reverse_pairing_bound (π : Equiv.Perm ι) (F F' a D D' : ι → ℝ)
    (A K α s : ℝ)
    (hD0 : ∀ γ, 0 ≤ D γ) (hD'0 : ∀ γ, 0 ≤ D' γ)
    (hA : 0 ≤ A) (hK : 0 ≤ K) (hα : 0 ≤ α)
    (ha : ∀ γ, |a γ| ≤ K)
    (hF : ∑ γ, F γ ^ 2 ≤ A ^ 2) (hF' : ∑ γ, F' γ ^ 2 ≤ A ^ 2)
    (hFproj : ∀ B : Finset ι, ∑ γ ∈ B, D γ ≤ s → ∑ γ ∈ B, F γ ^ 2 ≤ α ^ 2)
    (hF'proj : ∀ B : Finset ι, ∑ γ ∈ B, D' γ ≤ s → ∑ γ ∈ B, F' γ ^ 2 ≤ α ^ 2)
    (hov : ∑ γ, min (D γ) (D' (π.symm γ)) ≤ s) :
    |∑ γ, F' γ * wperm π.symm (fun δ => a (π.symm δ)) F γ| ≤ 2 * A * α * K := by
  have hov' : ∑ γ, min (D' γ) (D (π.symm.symm γ)) ≤ s := by
    calc ∑ γ, min (D' γ) (D (π.symm.symm γ))
          = ∑ γ, min (D (π γ)) (D' (π.symm (π γ))) := by
            refine Finset.sum_congr rfl (fun γ _ => ?_)
            rw [Equiv.symm_symm, Equiv.symm_apply_apply, min_comm]
      _ = ∑ δ, min (D δ) (D' (π.symm δ)) :=
            Equiv.sum_comp π (fun δ => min (D δ) (D' (π.symm δ)))
      _ ≤ s := hov
  exact MQFlat.weighted_perm_pairing_bound π.symm F' F (fun δ => a (π.symm δ)) D' D
    A K α s hD'0 hD0 hA hK hα (fun δ => ha _) hF' hF hF'proj hFproj hov'

-- Scope: both ordered comparisons, `⟨F, W F'⟩` and `⟨F', Wᵀ F⟩`, under one
-- overlap hypothesis.
theorem pairing_bound_both_orders (π : Equiv.Perm ι) (F F' a D D' : ι → ℝ)
    (A K α s : ℝ)
    (hD0 : ∀ γ, 0 ≤ D γ) (hD'0 : ∀ γ, 0 ≤ D' γ)
    (hA : 0 ≤ A) (hK : 0 ≤ K) (hα : 0 ≤ α)
    (ha : ∀ γ, |a γ| ≤ K)
    (hF : ∑ γ, F γ ^ 2 ≤ A ^ 2) (hF' : ∑ γ, F' γ ^ 2 ≤ A ^ 2)
    (hFproj : ∀ B : Finset ι, ∑ γ ∈ B, D γ ≤ s → ∑ γ ∈ B, F γ ^ 2 ≤ α ^ 2)
    (hF'proj : ∀ B : Finset ι, ∑ γ ∈ B, D' γ ≤ s → ∑ γ ∈ B, F' γ ^ 2 ≤ α ^ 2)
    (hov : ∑ γ, min (D γ) (D' (π.symm γ)) ≤ s) :
    |∑ δ, F δ * wperm π a F' δ| ≤ 2 * A * α * K ∧
      |∑ γ, F' γ * wperm π.symm (fun δ => a (π.symm δ)) F γ| ≤ 2 * A * α * K :=
  ⟨MQFlat.weighted_perm_pairing_bound π F F' a D D' A K α s hD0 hD'0 hA hK hα ha
      hF hF' hFproj hF'proj hov,
    reverse_pairing_bound π F F' a D D' A K α s hD0 hD'0 hA hK hα ha
      hF hF' hFproj hF'proj hov⟩

end MQMorTranscript

#print axioms MQMorTranscript.wperm_sq_bound_iff
#print axioms MQMorTranscript.wpermMatrix_transpose
#print axioms MQMorTranscript.wperm_transpose_apply
#print axioms MQMorTranscript.wperm_adjoint
#print axioms MQMorTranscript.reverse_pairing_bound
#print axioms MQMorTranscript.pairing_bound_both_orders
