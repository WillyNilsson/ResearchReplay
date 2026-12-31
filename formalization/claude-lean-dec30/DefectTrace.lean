import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NoncommRing

/-!
# DefectTrace

Trace identities for the scalar defect. The setting is an arbitrary associative
ℚ-algebra `A` with a ℚ-linear trace `τ : A → ℚ` that is cyclic on two-fold
products: `τ (x*y) = τ (y*x)`.

Longer cyclic moves are obtained only by regrouping via associativity and then
applying the two-factor rule.
-/

namespace DefectTrace

variable {A : Type*} [Ring A] [Algebra ℚ A]

/-- The double commutator `W_L(X) = [[L,X],L]`. -/
def W (L X : A) : A := (L * X - X * L) * L - L * (L * X - X * L)

-- Scope: self-adjointness of `W_L` for the cyclic trace pairing.
-- The statement is `τ(W(X) Y) = τ(X W(Y))`.
theorem W_selfAdjoint (τ : A →ₗ[ℚ] ℚ) (hτ : ∀ x y : A, τ (x * y) = τ (y * x))
    (L X Y : A) : τ (W L X * Y) = τ (X * W L Y) := by
  have hW1 : W L X * Y = L*X*L*Y + L*X*L*Y - X*L*L*Y - L*L*X*Y := by
    unfold W; noncomm_ring
  have hW2 : X * W L Y = X*L*Y*L + X*L*Y*L - X*Y*L*L - X*L*L*Y := by
    unfold W; noncomm_ring
  have e1 : τ (L*X*L*Y) = τ (X*L*Y*L) := by
    have := hτ L (X*L*Y)
    simpa only [mul_assoc] using this
  have e2 : τ (L*L*X*Y) = τ (X*Y*L*L) := by
    have := hτ (L*L) (X*Y)
    simpa only [mul_assoc] using this
  rw [hW1, hW2]
  simp only [map_add, map_sub]
  linarith

-- Scope: with `H = [L,F]` and `[H,L] = 2L`, one has `τ(H²) = 2 τ(L F)`.
theorem trace_H_sq (τ : A →ₗ[ℚ] ℚ) (hτ : ∀ x y : A, τ (x * y) = τ (y * x))
    (L F H : A) (hH : H = L * F - F * L) (hHL : H * L - L * H = (2:ℚ) • L) :
    τ (H * H) = 2 * τ (L * F) := by
  calc τ (H * H) = τ (H * (L * F - F * L)) := by rw [← hH]
    _ = τ (H * L * F) - τ (H * F * L) := by
        rw [mul_sub, map_sub, mul_assoc, mul_assoc]
    _ = τ (H * L * F) - τ (L * H * F) := by
        rw [hτ (H * F) L, mul_assoc L H F]
    _ = τ ((H * L - L * H) * F) := by rw [sub_mul, map_sub]
    _ = τ (((2:ℚ) • L) * F) := by rw [hHL]
    _ = 2 * τ (L * F) := by rw [smul_mul_assoc, map_smul, smul_eq_mul]

-- Scope: for an arbitrary `S` we have
-- `τ(F (L - W(S)/2)) = τ(H²)/2 - τ(L S)`.
theorem trace_FU (τ : A →ₗ[ℚ] ℚ) (hτ : ∀ x y : A, τ (x * y) = τ (y * x))
    (L F H : A) (hH : H = L * F - F * L) (hHL : H * L - L * H = (2:ℚ) • L)
    (S : A) :
    τ (F * (L - (1/2:ℚ) • W L S)) = τ (H * H) / 2 - τ (L * S) := by
  have hWF : W L F = (2:ℚ) • L := by
    unfold W
    rw [← hH]
    exact hHL
  have h2 := trace_H_sq τ hτ L F H hH hHL
  have hFW : τ (F * W L S) = 2 * τ (L * S) := by
    rw [← W_selfAdjoint τ hτ L F S, hWF, smul_mul_assoc, map_smul, smul_eq_mul]
  have hFL : τ (F * L) = τ (L * F) := hτ F L
  rw [mul_sub, map_sub, mul_smul_comm, map_smul, smul_eq_mul, hFW]
  linarith

-- Scope: suppose `W(S₁) - 2L` pairs to zero with `S₂`, and `W(S₂) - 2L`
-- pairs to zero with `S₁`. Then `τ(L S₁) = τ(L S₂)`.
theorem trace_LS_eq_of_pairings (τ : A →ₗ[ℚ] ℚ)
    (hτ : ∀ x y : A, τ (x * y) = τ (y * x)) (L S₁ S₂ : A)
    (h1 : τ ((W L S₁ - (2:ℚ) • L) * S₂) = 0)
    (h2 : τ ((W L S₂ - (2:ℚ) • L) * S₁) = 0) :
    τ (L * S₁) = τ (L * S₂) := by
  have a := W_selfAdjoint τ hτ L S₁ S₂
  have b1 : τ (W L S₁ * S₂) = 2 * τ (L * S₂) := by
    have := h1
    rw [sub_mul, map_sub, smul_mul_assoc, map_smul, smul_eq_mul] at this
    linarith
  have b2 : τ (W L S₂ * S₁) = 2 * τ (L * S₁) := by
    have := h2
    rw [sub_mul, map_sub, smul_mul_assoc, map_smul, smul_eq_mul] at this
    linarith
  have c : τ (S₁ * W L S₂) = τ (W L S₂ * S₁) := hτ _ _
  linarith

-- Scope: let `B` be a subalgebra containing `S₁` and `S₂`; it need not contain `F`.
-- Suppose each `W(Sᵢ) - 2L` lies in the trace radical relative to `B`.
-- Then `τ(L S₁) = τ(L S₂)`.
-- Hence the defect `τ(F (L - W(S)/2))` does not depend on the choice of `S`.
theorem defect_independent (τ : A →ₗ[ℚ] ℚ)
    (hτ : ∀ x y : A, τ (x * y) = τ (y * x))
    (L F H : A) (hH : H = L * F - F * L) (hHL : H * L - L * H = (2:ℚ) • L)
    (B : Subalgebra ℚ A) (S₁ S₂ : A) (hS₁ : S₁ ∈ B) (hS₂ : S₂ ∈ B)
    (hR₁ : ∀ b ∈ B, τ ((W L S₁ - (2:ℚ) • L) * b) = 0)
    (hR₂ : ∀ b ∈ B, τ ((W L S₂ - (2:ℚ) • L) * b) = 0) :
    τ (L * S₁) = τ (L * S₂) ∧
    τ (F * (L - (1/2:ℚ) • W L S₁)) = τ (F * (L - (1/2:ℚ) • W L S₂)) := by
  have e := trace_LS_eq_of_pairings τ hτ L S₁ S₂ (hR₁ S₂ hS₂) (hR₂ S₁ hS₁)
  refine ⟨e, ?_⟩
  rw [trace_FU τ hτ L F H hH hHL S₁, trace_FU τ hτ L F H hH hHL S₂, e]

end DefectTrace

#print axioms DefectTrace.W_selfAdjoint
#print axioms DefectTrace.trace_H_sq
#print axioms DefectTrace.trace_FU
#print axioms DefectTrace.trace_LS_eq_of_pairings
#print axioms DefectTrace.defect_independent
