import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# MassSchur: block positivity test (Schur complement) in real inner product spaces

Setting: `H`, `K` real inner product spaces, `C : H →ₗ[ℝ] K` and `D : K →ₗ[ℝ] H`
adjoint to each other, i.e. `⟪x, C y⟫ = ⟪D x, y⟫` for all `x : K`, `y : H`.
`R : K → ℝ` is an arbitrary function (the "upper-left block" quadratic form).
The block form is `Φ(x,y) = R x + 2⟪x, C y⟫ + ‖y‖²`, the abstract analogue of the matrix
`[[R, C], [Cᵀ, I]]` in the manuscript.  The positivity test says `Φ ≥ 0` iff
`‖D x‖² ≤ R x`, i.e. `CCᵀ ≤ R`.
-/

open scoped RealInnerProductSpace

namespace MassSchur

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]

/-- Exact completion of the square. -/
theorem complete_sq (C : H →ₗ[ℝ] K) (D : K →ₗ[ℝ] H)
    (hadj : ∀ (x : K) (y : H), ⟪x, C y⟫ = ⟪D x, y⟫) (R : K → ℝ) (x : K) (y : H) :
    R x + 2 * ⟪x, C y⟫ + ‖y‖ ^ 2 = (R x - ‖D x‖ ^ 2) + ‖y + D x‖ ^ 2 := by
  rw [hadj, norm_add_sq_real]
  have := real_inner_comm (D x) y
  linarith

/-- Value of the block form at `y = -D x`. -/
theorem value_at_neg (C : H →ₗ[ℝ] K) (D : K →ₗ[ℝ] H)
    (hadj : ∀ (x : K) (y : H), ⟪x, C y⟫ = ⟪D x, y⟫) (R : K → ℝ) (x : K) :
    R x + 2 * ⟪x, C (-D x)⟫ + ‖-D x‖ ^ 2 = R x - ‖D x‖ ^ 2 := by
  rw [complete_sq C D hadj R x (-D x)]
  have h0 : ‖-D x + D x‖ ^ 2 = 0 := by simp
  linarith

-- Scope: block positivity (semidefinite) test, Φ ≥ 0 on K × H ↔ ‖D x‖² ≤ R x.
theorem block_psd_iff (C : H →ₗ[ℝ] K) (D : K →ₗ[ℝ] H)
    (hadj : ∀ (x : K) (y : H), ⟪x, C y⟫ = ⟪D x, y⟫) (R : K → ℝ) :
    (∀ (x : K) (y : H), 0 ≤ R x + 2 * ⟪x, C y⟫ + ‖y‖ ^ 2) ↔
      ∀ x : K, ‖D x‖ ^ 2 ≤ R x := by
  constructor
  · intro h x
    have := h x (-D x)
    rw [value_at_neg C D hadj R x] at this
    linarith
  · intro h x y
    rw [complete_sq C D hadj R x y]
    have h1 := h x
    have h2 := sq_nonneg ‖y + D x‖
    linarith

-- Scope: strictly positive form on every nonzero pair, assuming R 0 = 0.
theorem block_pd_iff (C : H →ₗ[ℝ] K) (D : K →ₗ[ℝ] H)
    (hadj : ∀ (x : K) (y : H), ⟪x, C y⟫ = ⟪D x, y⟫) (R : K → ℝ) (hR0 : R 0 = 0) :
    (∀ (x : K) (y : H), (x ≠ 0 ∨ y ≠ 0) → 0 < R x + 2 * ⟪x, C y⟫ + ‖y‖ ^ 2) ↔
      ∀ x : K, x ≠ 0 → ‖D x‖ ^ 2 < R x := by
  constructor
  · intro h x hx
    have := h x (-D x) (Or.inl hx)
    rw [value_at_neg C D hadj R x] at this
    linarith
  · intro h x y hxy
    by_cases hx : x = 0
    · subst hx
      have hy : y ≠ 0 := hxy.resolve_left (fun h => h rfl)
      rw [hR0, inner_zero_left]
      have hn : 0 < ‖y‖ := norm_pos_iff.mpr hy
      have := pow_pos hn 2
      linarith
    · rw [complete_sq C D hadj R x y]
      have h1 := h x hx
      have h2 := sq_nonneg ‖y + D x‖
      linarith

-- Scope: kernel criterion: if CCᵀ ≤ R (i.e. ‖D x‖² ≤ R x) then R x = 0 forces D x = 0.
theorem kernel_criterion (D : K →ₗ[ℝ] H) (R : K → ℝ)
    (h : ∀ x : K, ‖D x‖ ^ 2 ≤ R x) (x : K) (hx : R x = 0) : D x = 0 := by
  have h1 := h x
  rw [hx] at h1
  have h2 : ‖D x‖ ^ 2 = 0 := le_antisymm h1 (sq_nonneg _)
  have h3 : ‖D x‖ = 0 := (pow_eq_zero_iff two_ne_zero).mp h2
  exact norm_eq_zero.mp h3

end MassSchur

#print axioms MassSchur.block_psd_iff
#print axioms MassSchur.block_pd_iff
#print axioms MassSchur.kernel_criterion
