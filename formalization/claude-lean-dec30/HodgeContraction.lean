import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# HodgeContraction

The finite linear algebra behind the determinant sign trick of §13.
A vector `x : I → K` is identified with its tensor square `x ⊗ x`, encoded as the
family of pair products `(i, j) ↦ x i * x j`. No geometry of monodromy is formalized.
The group `R°`-invariance and the algebraicity of `T₊`, `T₋^{⊗2}` are encoded only as
the hypotheses that the lift fixes `T₊` and preserves the pair products of `T₋`.
-/

namespace HodgeContraction

variable {K I : Type*} [Field K]

/-- Equality of all pair products (tensor squares) forces `y = x` or `y = -x`.
No characteristic assumption and no nonvanishing of entries is needed. -/
theorem pair_products_sign (x y : I → K) (h : ∀ i j, x i * x j = y i * y j) :
    y = x ∨ y = -x := by
  by_cases hx : ∀ i, x i = 0
  · left
    funext i
    have h2 : y i * y i = 0 := by rw [← h i i, hx i, mul_zero]
    rw [hx i]
    exact mul_self_eq_zero.mp h2
  · push_neg at hx
    obtain ⟨i0, hi0⟩ := hx
    have hsq : y i0 * y i0 = x i0 * x i0 := (h i0 i0).symm
    have hfac : (y i0 - x i0) * (y i0 + x i0) = 0 := by linear_combination hsq
    rcases mul_eq_zero.mp hfac with h1 | h1
    · left
      funext j
      have hj := h i0 j
      have h3 : x i0 * (y j - x j) = 0 := by linear_combination -hj - y j * h1
      rcases mul_eq_zero.mp h3 with h4 | h4
      · exact absurd h4 hi0
      · linear_combination h4
    · right
      funext j
      have hj := h i0 j
      have h3 : x i0 * (y j + x j) = 0 := by linear_combination hj + y j * h1
      rcases mul_eq_zero.mp h3 with h4 | h4
      · exact absurd h4 hi0
      · show y j = -x j
        linear_combination h4

/-- A group acting linearly on `I → K` and preserving the pair products of a
distinguished vector `x` along its orbit fixes `x`, provided every element is a square. -/
theorem fixed_of_squares {G : Type*} [Group G] (ρ : G →* Module.End K (I → K))
    (x : I → K) (hpres : ∀ g i j, ρ g x i * ρ g x j = x i * x j)
    (hsq : ∀ g : G, ∃ h, h * h = g) : ∀ g, ρ g x = x := by
  intro g
  obtain ⟨h, rfl⟩ := hsq g
  have hm : ρ (h * h) x = ρ h (ρ h x) := by rw [map_mul]; rfl
  rcases pair_products_sign x (ρ h x) (fun i j => (hpres h i j).symm) with e | e
  · rw [hm, e, e]
  · rw [hm, e, map_neg, e, neg_neg]

/-- The invariant part `T₊ = (T + σ T)/2`. -/
def tPlus (σ : Module.End K (I → K)) (T : I → K) : I → K := (2 : K)⁻¹ • (T + σ T)

/-- The anti-invariant part `T₋ = (T - σ T)/2`. -/
def tMinus (σ : Module.End K (I → K)) (T : I → K) : I → K := (2 : K)⁻¹ • (T - σ T)

/-- Invariant-projection identities: `T = T₊ + T₋`, `σ T₊ = T₊`, `σ T₋ = -T₋`, and the
average of `(T₊ + T₋)^{⊗2}` with its reflection `(σ ⊗ σ)` equals `T₊^{⊗2} + T₋^{⊗2}`. -/
theorem projection_identity (σ : Module.End K (I → K)) (hσ : ∀ v, σ (σ v) = v)
    (T : I → K) (h2 : (2 : K) ≠ 0) :
    T = tPlus σ T + tMinus σ T ∧ σ (tPlus σ T) = tPlus σ T ∧
      σ (tMinus σ T) = -tMinus σ T ∧
      ∀ i j, ((tPlus σ T + tMinus σ T) i * (tPlus σ T + tMinus σ T) j +
          (σ (tPlus σ T + tMinus σ T)) i * (σ (tPlus σ T + tMinus σ T)) j) / 2 =
        tPlus σ T i * tPlus σ T j + tMinus σ T i * tMinus σ T j := by
  have hinv : (2 : K) * (2 : K)⁻¹ = 1 := mul_inv_cancel₀ h2
  have hdec : T = tPlus σ T + tMinus σ T := by
    funext i
    simp only [tPlus, tMinus, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (-(T i)) * hinv
  have hp : σ (tPlus σ T) = tPlus σ T := by
    unfold tPlus
    rw [map_smul, map_add, hσ, add_comm]
  have hm : σ (tMinus σ T) = -tMinus σ T := by
    unfold tMinus
    rw [map_smul, map_sub, hσ, ← smul_neg, neg_sub]
  refine ⟨hdec, hp, hm, ?_⟩
  have hu : σ (tPlus σ T + tMinus σ T) = tPlus σ T - tMinus σ T := by
    rw [map_add, hp, hm, sub_eq_add_neg]
  intro i j
  rw [hu]
  simp only [Pi.add_apply, Pi.sub_apply]
  rw [div_eq_iff h2]
  ring

/-- Determinant sign trick (§13, finite algebra only): over a field of characteristic
zero, if a linear action of a group in which every element is a square fixes `T₊` and
preserves the tensor square of `T₋`, then it fixes `T`. -/
theorem lift_fixes_T [CharZero K] {G : Type*} [Group G] (ρ : G →* Module.End K (I → K))
    (σ : Module.End K (I → K)) (hσ : ∀ v, σ (σ v) = v) (T : I → K)
    (hsq : ∀ g : G, ∃ h, h * h = g)
    (hplus : ∀ g, ρ g (tPlus σ T) = tPlus σ T)
    (hminus : ∀ g i j, ρ g (tMinus σ T) i * ρ g (tMinus σ T) j =
      tMinus σ T i * tMinus σ T j) :
    ∀ g, ρ g T = T := by
  have h2 : (2 : K) ≠ 0 := by exact_mod_cast (show (2 : ℕ) ≠ 0 by norm_num)
  intro g
  have hT : T = tPlus σ T + tMinus σ T := (projection_identity σ hσ T h2).1
  rw [hT, map_add, hplus g, fixed_of_squares ρ _ hminus hsq g]

end HodgeContraction

#print axioms HodgeContraction.pair_products_sign
#print axioms HodgeContraction.fixed_of_squares
#print axioms HodgeContraction.projection_identity
#print axioms HodgeContraction.lift_fixes_T
