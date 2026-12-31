import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# SpacedPairing

Abstract rank-two determinant argument and character lemmas behind the
pairing construction (Section 7). No Hodge group theory is formalized.
Only the matrix and group statements are proved here.
-/

namespace SpacedPairing

open Matrix

/-- Scope: rank-two determinant identity. If `g * C * hᵀ = c • C` for 2x2
matrices over a field and `det C ≠ 0`, then `c^2 = det g * det h`.
Invertibility of `g` and `h` is not needed, so this is slightly more general. -/
theorem sq_eq_det_mul_det {K : Type*} [Field K]
    (g h C : Matrix (Fin 2) (Fin 2) K) (c : K)
    (hC : C.det ≠ 0) (hrel : g * C * h.transpose = c • C) :
    c ^ 2 = g.det * h.det := by
  have hd := congrArg Matrix.det hrel
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul,
    Fintype.card_fin] at hd
  apply mul_right_cancel₀ hC
  rw [← hd]
  ring

/-- Auxiliary lemma: if `(2:ℂ)^n = 1` for an integer `n`, then `n = 0`. -/
theorem two_zpow_eq_one {n : ℤ} (h : (2 : ℂ) ^ n = 1) : n = 0 := by
  have key : ∀ m : ℕ, (2 : ℂ) ^ m = 1 → m = 0 := by
    intro m hm
    have hn : ((2 ^ m : ℕ) : ℂ) = ((1 : ℕ) : ℂ) := by
      push_cast
      exact hm
    have hn' : 2 ^ m = 1 := Nat.cast_injective hn
    cases m with
    | zero => rfl
    | succ m =>
      rw [pow_succ] at hn'
      omega
  rcases Int.eq_nat_or_neg n with ⟨m, hm | hm⟩
  · subst hm
    rw [zpow_natCast] at h
    rw [key m h]
    rfl
  · subst hm
    rw [zpow_neg, zpow_natCast] at h
    have h' : (2 : ℂ) ^ m = 1 := inv_eq_one.mp h
    rw [key m h']
    rfl

/-- Scope: Laurent character lemma. If `z^(2k) = 1` for every `z : ℂˣ`,
then `k = 0`. -/
theorem laurent_square_trivial (k : ℤ) (h : ∀ z : ℂˣ, z ^ (2 * k) = 1) :
    k = 0 := by
  have h1 := congrArg (fun u : ℂˣ => (u : ℂ)) (h (Units.mk0 2 two_ne_zero))
  simp only [Units.val_zpow_eq_zpow_val, Units.val_mk0, Units.val_one] at h1
  have h2 := two_zpow_eq_one h1
  omega

/-- Scope: group lemma. A character whose square is trivial is trivial on a
group in which every element is a square. -/
theorem character_trivial_of_sq_trivial {G M : Type*} [Group G] [CommMonoid M]
    (χ : G →* M) (hsq : ∀ g : G, ∃ x : G, g = x ^ 2)
    (htriv : ∀ g : G, χ g ^ 2 = 1) :
    ∀ g : G, χ g = 1 := by
  intro g
  obtain ⟨x, rfl⟩ := hsq g
  rw [map_pow]
  exact htriv x

end SpacedPairing

#print axioms SpacedPairing.sq_eq_det_mul_det
#print axioms SpacedPairing.laurent_square_trivial
#print axioms SpacedPairing.character_trivial_of_sq_trivial
