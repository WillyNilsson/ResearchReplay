module

public import Nilsson.ConeGauss
public import Nilsson.ConeSum
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.FieldTheory.Finiteness
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A rank-sensitive Fourier bound for the cone, by averaging
quadratic sums on the vector parameters. -/

@[expose] public section
noncomputable section
namespace Nilsson.Cone
open Matrix Module Finset
open scoped Classical

variable {k ι : Type*} [Field k]
  (χ : AddChar (Matrix ι ι k) ℂ)

def dilate (t : kˣ) : AddChar (Matrix ι ι k) ℂ where
  toFun A := χ ((t : k) • A)
  map_zero_eq_one' := by simp
  map_add_eq_mul' A B := by rw [smul_add,χ.map_add_eq_mul]

theorem radical_dilate (t : kˣ) : radical (dilate χ t) = radical χ := by
  have he (x y : ι → k) : dilate χ t (polar x y) = χ (polar x ((t : k) • y)) := by
    simp [dilate,polar,vecMulVec_smul,smul_vecMulVec,smul_add]
  apply Submodule.ext
  intro x
  constructor
  · intro hx y
    have h : dilate χ t (polar x ((t : k)⁻¹ • y)) = 1 := hx _
    rwa [he,smul_inv_smul₀ t.ne_zero] at h
  intro hx y
  rw [he]
  exact hx _

variable [Fintype k] [Fintype ι]

def fourier := ∑ A : Points k ι, χ A.val

theorem averaging :
    ∑ t : kˣ, gauss (dilate χ t) = (Fintype.card kˣ : ℂ) * fourier χ := by
  rw [← nsmul_eq_mul]
  exact sum_points χ

theorem bound_real (odd : (2 : k) ≠ 0) (r : ℝ) (hr : 0 ≤ r)
    (h : r^2 * (Nat.card (radical χ) : ℝ) ≤ (Fintype.card (ι → k) : ℝ)) :
    r * ‖fourier χ‖ ≤ (Fintype.card (Points k ι) : ℝ) := by
  have ht (t : kˣ) : r * ‖gauss (dilate χ t)‖ ≤ (Fintype.card (ι → k) : ℝ) := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,norm_identity _ odd,radical_dilate,← mul_assoc,pow_two (Fintype.card _ : ℝ)]
    exact mul_le_mul_of_nonneg_right h (by positivity)
  have he := sum_le_sum (s := univ) (fun t _ => ht t)
  rw [← mul_sum,sum_const,card_univ,nsmul_eq_mul] at he
  have hh := (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hr).trans he
  rw [averaging,norm_mul,Complex.norm_natCast,mul_left_comm] at hh
  rw [point_count]
  exact le_of_mul_le_mul_left hh (by exact_mod_cast Fintype.card_pos)

theorem power_bound (n : ℕ)
    (h : finrank k (radical χ) + n ≤ finrank k (ι → k)) :
    Nat.card k ^ n * Nat.card (radical χ) ≤ Fintype.card (ι → k) := by
  rw [← Nat.card_eq_fintype_card,Module.natCard_eq_pow_finrank (K := k) (V := radical χ),
    Module.natCard_eq_pow_finrank (K := k) (V := ι → k),← pow_add,add_comm]
  exact Nat.pow_le_pow_right Nat.card_pos h

theorem fourier_bound (odd : (2 : k) ≠ 0) (h : Frequency χ) :
    Real.sqrt (Nat.card k) * ‖fourier χ‖ ≤ (Fintype.card (Points k ι) : ℝ) := by
  apply bound_real χ odd _ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (by positivity)]
  have he := power_bound χ 1 (Submodule.finrank_lt (proper χ odd h))
  rw [pow_one] at he
  exact_mod_cast he

end Nilsson.Cone
end
