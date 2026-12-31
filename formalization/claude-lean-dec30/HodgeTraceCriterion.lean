import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Abstract trace obstruction criterion ((2) ↔ (3) of Section 1 of `bridge`)

We work over a field `K` (for example `ℚ`) with finite-dimensional spaces
`A` (degree -1), `B` (degree 0) and `C` (degree +1). We are given linear maps
`D : A → B` and `E : B → C`, a pairing `pB` on `B × B` that is nondegenerate in
its first slot, and a perfect pairing `pAC` on `A × C`. Perfect means
nondegenerate on both sides. These maps satisfy the trace-adjoint identity
`pB (D a) b = ε * pAC a (E b)` with `ε ≠ 0`. This covers both `ε = 1` and the
negative sign `ε = -1`.

The statement is that `h` annihilates `ker E` iff `h ∈ range D`.

The surjectivity `A ≃ Dual C` is *derived* from two-sided nondegeneracy by a
dimension count. The annihilator statement is derived from the standard
identity `range (E.dualMap) = (ker E).dualAnnihilator`.
-/

namespace HodgeTraceCriterion

variable {K A B C : Type*} [Field K]
  [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
  [AddCommGroup C] [Module K C]

/-- A two-sided nondegenerate pairing between finite-dimensional spaces
identifies `A` with the dual of `C` (surjectivity part). -/
theorem surjective_of_perfect [FiniteDimensional K A] [FiniteDimensional K C]
    (p : A →ₗ[K] C →ₗ[K] K)
    (hL : ∀ a, (∀ c, p a c = 0) → a = 0)
    (hR : ∀ c, (∀ a, p a c = 0) → c = 0) :
    Function.Surjective p := by
  let q : A →ₗ[K] Module.Dual K C := p
  let r : C →ₗ[K] Module.Dual K A := p.flip
  have hinjL : Function.Injective q := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro a ha
    exact hL a (fun c => by
      have := LinearMap.congr_fun ha c
      simpa [q] using this)
  have hinjR : Function.Injective r := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    exact hR c (fun a => by
      have := LinearMap.congr_fun hc a
      simpa [r] using this)
  have h1 : Module.finrank K A ≤ Module.finrank K (Module.Dual K C) :=
    LinearMap.finrank_le_finrank_of_injective hinjL
  have h2 : Module.finrank K C ≤ Module.finrank K (Module.Dual K A) :=
    LinearMap.finrank_le_finrank_of_injective hinjR
  rw [Subspace.dual_finrank_eq] at h1 h2
  have heq : Module.finrank K A = Module.finrank K (Module.Dual K C) := by
    rw [Subspace.dual_finrank_eq]
    exact le_antisymm h1 h2
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).1 hinjL

/-- Main theorem (scope: abstract (2) ↔ (3)). Let `pB` be nondegenerate in the
first slot and `pAC` be perfect (two-sided nondegenerate). Assume the
trace-adjoint identity `pB (D a) b = ε * pAC a (E b)` with `ε ≠ 0`. Then for
`h : B` we have: `h` pairs to zero with every `b ∈ ker E` iff `h = D a` for
some `a`. -/
theorem annihilator_iff_exists
    [FiniteDimensional K A] [FiniteDimensional K B] [FiniteDimensional K C]
    (D : A →ₗ[K] B) (E : B →ₗ[K] C)
    (pB : B →ₗ[K] B →ₗ[K] K) (pAC : A →ₗ[K] C →ₗ[K] K)
    (hB : ∀ x, (∀ b, pB x b = 0) → x = 0)
    (hL : ∀ a, (∀ c, pAC a c = 0) → a = 0)
    (hR : ∀ c, (∀ a, pAC a c = 0) → c = 0)
    (ε : K) (hε : ε ≠ 0)
    (hadj : ∀ a b, pB (D a) b = ε * pAC a (E b)) (h : B) :
    (∀ b, E b = 0 → pB h b = 0) ↔ ∃ a, D a = h := by
  constructor
  · intro hann
    have hφ : (pB h : Module.Dual K B) ∈ (LinearMap.ker E).dualAnnihilator := by
      rw [Submodule.mem_dualAnnihilator]
      intro b hb
      exact hann b (LinearMap.mem_ker.1 hb)
    rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hφ
    obtain ⟨ψ, hψ⟩ := LinearMap.mem_range.1 hφ
    obtain ⟨a, ha⟩ := surjective_of_perfect pAC hL hR ψ
    refine ⟨ε⁻¹ • a, ?_⟩
    have hz : D (ε⁻¹ • a) - h = 0 := by
      apply hB
      intro b
      have hψb : ψ (E b) = pB h b := by
        have := LinearMap.congr_fun hψ b
        rw [LinearMap.dualMap_apply] at this
        exact this
      have e1 : pB (D (ε⁻¹ • a)) b = pB h b := by
        rw [hadj, map_smul, LinearMap.smul_apply, ha, smul_eq_mul, hψb,
          ← mul_assoc, mul_inv_cancel₀ hε, one_mul]
      rw [map_sub, LinearMap.sub_apply, e1, sub_self]
    exact sub_eq_zero.1 hz
  · rintro ⟨a, rfl⟩ b hb
    rw [hadj, hb, map_zero, mul_zero]

/-- Instantiation of the trace-adjoint identity for commutators. Take an
associative `K`-algebra with a cyclic trace `τ(xy) = τ(yx)` and pairing
`τ(xy)`. Then `τ([e,f] t) = - τ(f [e,t])`. This is the identity with `ε = -1`
for `D = E = [e,-]`. -/
theorem trace_commutator_adjoint {R : Type*} [Ring R] [Algebra K R]
    (τ : R →ₗ[K] K) (hτ : ∀ x y, τ (x * y) = τ (y * x)) (e f t : R) :
    τ ((e * f - f * e) * t) = -τ (f * (e * t - t * e)) := by
  have h1 : τ (e * f * t) = τ (f * (t * e)) := by
    rw [mul_assoc, hτ, mul_assoc]
  have h2 : τ (f * e * t) = τ (f * (e * t)) := by
    rw [mul_assoc]
  rw [sub_mul, mul_sub, map_sub, map_sub, h1, h2]
  ring

end HodgeTraceCriterion

#print axioms HodgeTraceCriterion.annihilator_iff_exists
#print axioms HodgeTraceCriterion.trace_commutator_adjoint
