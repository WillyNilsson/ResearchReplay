import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith

/-!
# HalfSpan

Setting: `V`, `W` real inner product spaces (`V` finite-dimensional where needed),
a finite family `C i : W →ₗ V` with adjoints `A i : V →ₗ W`, stated explicitly as
`⟪C i w, v⟫ = ⟪w, A i v⟫`. The ranges of the `C i` span `V`.
`M = ∑ i, C i ∘ A i` is the sum of Gram operators.

We prove:
* `M` is positive definite.
* `M` is injective, and invertible when `V` is finite-dimensional.
* The sign statement for a real eigenvector `v` of `M σ` with eigenvalue `λ`,
  where `σ` is an involution commuting with `M`: `σ v = v` if `λ > 0`, and
  `σ v = -v` if `λ < 0`.

The sign statement is proved by the splitting `v ± σ v`, with no spectral theory.
It needs neither orthogonality of `σ` nor `v ≠ 0`, so it is stated without these
hypotheses. This gives a slightly stronger result.
-/

namespace HalfSpan

open scoped InnerProductSpace

variable {V W ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [Fintype ι]

/-- The sum of Gram operators `M = ∑ i, C i ∘ A i`. -/
def gramSum (C : ι → W →ₗ[ℝ] V) (A : ι → V →ₗ[ℝ] W) : V →ₗ[ℝ] V :=
  ∑ i, (C i).comp (A i)

theorem gramSum_inner (C : ι → W →ₗ[ℝ] V) (A : ι → V →ₗ[ℝ] W)
    (hA : ∀ i w v, ⟪C i w, v⟫_ℝ = ⟪w, A i v⟫_ℝ) (v : V) :
    ⟪gramSum C A v, v⟫_ℝ = ∑ i, ⟪A i v, A i v⟫_ℝ := by
  unfold gramSum
  rw [LinearMap.sum_apply, sum_inner]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [LinearMap.comp_apply, hA]

-- Scope: positive definiteness of the Gram sum when the ranges span V.
theorem gramSum_pos (C : ι → W →ₗ[ℝ] V) (A : ι → V →ₗ[ℝ] W)
    (hA : ∀ i w v, ⟪C i w, v⟫_ℝ = ⟪w, A i v⟫_ℝ)
    (hspan : ⨆ i, LinearMap.range (C i) = ⊤) (v : V) (hv : v ≠ 0) :
    0 < ⟪gramSum C A v, v⟫_ℝ := by
  rw [gramSum_inner C A hA v]
  have hnn : ∀ i ∈ (Finset.univ : Finset ι), 0 ≤ ⟪A i v, A i v⟫_ℝ :=
    fun i _ => real_inner_self_nonneg
  rcases (Finset.sum_nonneg hnn).lt_or_eq with h | h
  · exact h
  · exfalso
    have hz : ∀ i, A i v = 0 := fun i =>
      inner_self_eq_zero.mp
        ((Finset.sum_eq_zero_iff_of_nonneg hnn).mp h.symm i (Finset.mem_univ i))
    have hmem : v ∈ ⨆ i, LinearMap.range (C i) := by
      rw [hspan]; exact Submodule.mem_top
    let K : Submodule ℝ V :=
      { carrier := {x | ⟪x, v⟫_ℝ = 0}
        add_mem' := by
          intro a b ha hb
          show ⟪a + b, v⟫_ℝ = 0
          rw [inner_add_left, show ⟪a, v⟫_ℝ = 0 from ha,
            show ⟪b, v⟫_ℝ = 0 from hb, add_zero]
        zero_mem' := by
          show ⟪(0 : V), v⟫_ℝ = 0
          exact inner_zero_left _
        smul_mem' := by
          intro c x hx
          show ⟪c • x, v⟫_ℝ = 0
          rw [real_inner_smul_left, show ⟪x, v⟫_ℝ = 0 from hx, mul_zero] }
    have hle : (⨆ i, LinearMap.range (C i)) ≤ K := iSup_le fun i => by
      rintro x ⟨w, rfl⟩
      show ⟪C i w, v⟫_ℝ = 0
      rw [hA, hz i, inner_zero_right]
    have hperp : ⟪v, v⟫_ℝ = 0 := hle hmem
    exact hv (inner_self_eq_zero.mp hperp)

-- Scope: injectivity of the Gram sum.
theorem gramSum_injective (C : ι → W →ₗ[ℝ] V) (A : ι → V →ₗ[ℝ] W)
    (hA : ∀ i w v, ⟪C i w, v⟫_ℝ = ⟪w, A i v⟫_ℝ)
    (hspan : ⨆ i, LinearMap.range (C i) = ⊤) :
    Function.Injective (gramSum C A) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  by_contra hne
  have := gramSum_pos C A hA hspan v hne
  rw [hv, inner_zero_left] at this
  exact lt_irrefl _ this

-- Scope: invertibility of the Gram sum (V finite-dimensional), giving a
-- two-sided linear inverse.
theorem gramSum_invertible [FiniteDimensional ℝ V]
    (C : ι → W →ₗ[ℝ] V) (A : ι → V →ₗ[ℝ] W)
    (hA : ∀ i w v, ⟪C i w, v⟫_ℝ = ⟪w, A i v⟫_ℝ)
    (hspan : ⨆ i, LinearMap.range (C i) = ⊤) :
    Function.Bijective (gramSum C A) ∧
      ∃ N : V →ₗ[ℝ] V, N.comp (gramSum C A) = LinearMap.id ∧
        (gramSum C A).comp N = LinearMap.id := by
  have hi := gramSum_injective C A hA hspan
  have hs : Function.Surjective (gramSum C A) :=
    LinearMap.injective_iff_surjective.mp hi
  obtain ⟨e, he⟩ : ∃ e : V ≃ₗ[ℝ] V, ∀ x, e x = gramSum C A x :=
    ⟨LinearEquiv.ofBijective (gramSum C A) ⟨hi, hs⟩, fun x => by
      first
        | rw [LinearEquiv.ofBijective_apply]
        | rfl⟩
  refine ⟨⟨hi, hs⟩, e.symm.toLinearMap, ?_, ?_⟩
  · ext x
    change e.symm (gramSum C A x) = x
    rw [← he]
    exact e.symm_apply_apply x
  · ext x
    change gramSum C A (e.symm x) = x
    rw [← he]
    exact e.apply_symm_apply x

-- Scope: sign rule for real eigenvectors of M σ, with σ an involution
-- commuting with M. If (M σ) v = λ v, then σ v = v for λ > 0 and σ v = -v
-- for λ < 0. Proved via the splitting v ± σ v.
theorem eigen_sign (C : ι → W →ₗ[ℝ] V) (A : ι → V →ₗ[ℝ] W)
    (hA : ∀ i w v, ⟪C i w, v⟫_ℝ = ⟪w, A i v⟫_ℝ)
    (hspan : ⨆ i, LinearMap.range (C i) = ⊤)
    (σ : V →ₗ[ℝ] V) (hσ : ∀ x, σ (σ x) = x)
    (hcomm : ∀ x, σ (gramSum C A x) = gramSum C A (σ x))
    (lam : ℝ) (v : V) (hv : gramSum C A (σ v) = lam • v) :
    (0 < lam → σ v = v) ∧ (lam < 0 → σ v = -v) := by
  have h1 : gramSum C A v = lam • σ v := by
    have := congrArg σ hv
    rw [hcomm, hσ, map_smul] at this
    exact this
  constructor
  · intro hlam
    by_contra hne
    have hb0 : v - σ v ≠ 0 := sub_ne_zero.mpr (fun h => hne h.symm)
    have hM : gramSum C A (v - σ v) = (-lam) • (v - σ v) := by
      rw [map_sub, h1, hv, smul_sub, neg_smul, neg_smul, sub_neg_eq_add,
        neg_add_eq_sub]
    have hp := gramSum_pos C A hA hspan _ hb0
    rw [hM, real_inner_smul_left] at hp
    have hnn : 0 ≤ ⟪v - σ v, v - σ v⟫_ℝ := real_inner_self_nonneg
    nlinarith
  · intro hlam
    by_contra hne
    have hc0 : σ v + v ≠ 0 := fun h => hne (eq_neg_of_add_eq_zero_left h)
    have hM : gramSum C A (σ v + v) = lam • (σ v + v) := by
      rw [map_add, hv, h1, smul_add]
      exact add_comm _ _
    have hp := gramSum_pos C A hA hspan _ hc0
    rw [hM, real_inner_smul_left] at hp
    have hnn : 0 ≤ ⟪σ v + v, σ v + v⟫_ℝ := real_inner_self_nonneg
    nlinarith

end HalfSpan

#print axioms HalfSpan.gramSum_pos
#print axioms HalfSpan.gramSum_injective
#print axioms HalfSpan.gramSum_invertible
#print axioms HalfSpan.eigen_sign
