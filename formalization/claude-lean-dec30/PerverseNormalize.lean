import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing

/-!
# PerverseNormalize

The normalization step of the splitting construction (splitting.tex, §"The normalized
splitting"), abstracted to a general linear system.

Data: linear maps `E : A → B` and `L : B → A` over a field `K`, and a two-sided inverse `M`
of `L ∘ E`. Invertibility of `L ∘ E` is encoded by the two hypotheses
`hleft : ∀ a, M (L (E a)) = a` and `hright : ∀ a, L (E (M a)) = a`.

In the manuscript `E = ad E`, `L = ad Λ_E`, and `M = ((ad Λ_E)(ad E))⁻¹` on the weight `-r`
space.
-/

namespace PerverseNormalize

section Linear

variable {K A B : Type*} [Field K] [AddCommGroup A] [Module K A]
  [AddCommGroup B] [Module K B]
variable (E : A →ₗ[K] B) (L : B →ₗ[K] A) (M : A →ₗ[K] A)

-- Scope: direct sum decomposition `B = range E ⊕ ker L` when `L ∘ E` is invertible.
theorem isCompl_range_ker (hleft : ∀ a, M (L (E a)) = a)
    (hright : ∀ a, L (E (M a)) = a) :
    IsCompl (LinearMap.range E) (LinearMap.ker L) := by
  constructor
  · rw [Submodule.disjoint_def]
    intro x hx1 hx
    obtain ⟨a, rfl⟩ := LinearMap.mem_range.mp hx1
    have hx' : L (E a) = 0 := LinearMap.mem_ker.mp hx
    have ha : a = 0 := by
      have h := congrArg M hx'
      rw [hleft, map_zero] at h
      exact h
    rw [ha, map_zero]
  · rw [codisjoint_iff, Submodule.eq_top_iff']
    intro b
    rw [Submodule.mem_sup]
    refine ⟨E (M (L b)), LinearMap.mem_range.mpr ⟨M (L b), rfl⟩,
      b - E (M (L b)), ?_, by abel⟩
    rw [LinearMap.mem_ker, map_sub, hright, sub_self]

-- Scope: the explicit correction `U = -(LE)⁻¹ L b` satisfies `L (b + E U) = 0`.
theorem correction_spec (hright : ∀ a, L (E (M a)) = a) (b : B) :
    L (b + E (-(M (L b)))) = 0 := by
  simp [hright]

-- Scope: the correction is unique: any `u` with `L (b + E u) = 0` equals `-(LE)⁻¹ L b`.
theorem correction_unique (hleft : ∀ a, M (L (E a)) = a) (b : B) (u : A)
    (hu : L (b + E u) = 0) : u = -(M (L b)) := by
  have h1 : M (L (b + E u)) = 0 := by rw [hu, map_zero]
  rw [map_add, map_add, hleft] at h1
  calc u = (M (L b) + u) - M (L b) := by abel
    _ = -(M (L b)) := by rw [h1, zero_sub]

/-- The projector onto `range E` along `ker L`. -/
def proj : B →ₗ[K] B := E ∘ₗ M ∘ₗ L

theorem proj_apply (b : B) : proj E L M b = E (M (L b)) := rfl

theorem proj_fix_range (hleft : ∀ a, M (L (E a)) = a) (a : A) :
    proj E L M (E a) = E a := by
  rw [proj_apply, hleft]

theorem proj_kill_ker (k : B) (hk : L k = 0) : proj E L M k = 0 := by
  rw [proj_apply, hk, map_zero, map_zero]

theorem proj_idem (hright : ∀ a, L (E (M a)) = a) (b : B) :
    proj E L M (proj E L M b) = proj E L M b := by
  rw [proj_apply, proj_apply, hright]

-- Scope: uniqueness of the projector: any linear map fixing `range E` pointwise and
-- killing `ker L` equals `E ∘ (LE)⁻¹ ∘ L`.
theorem proj_unique (hleft : ∀ a, M (L (E a)) = a) (hright : ∀ a, L (E (M a)) = a)
    (P : B →ₗ[K] B) (h1 : ∀ a, P (E a) = E a) (h2 : ∀ k, L k = 0 → P k = 0) :
    P = proj E L M := by
  apply LinearMap.ext
  intro b
  have hk : L (b - E (M (L b))) = 0 := by rw [map_sub, hright, sub_self]
  have h := h2 _ hk
  rw [map_sub, h1] at h
  rw [proj_apply]
  exact sub_eq_zero.mp h

-- Scope: uniqueness of the idempotent with range `range E` and kernel `ker L`.
theorem proj_unique' (hleft : ∀ a, M (L (E a)) = a) (hright : ∀ a, L (E (M a)) = a)
    (P : B →ₗ[K] B) (hidem : ∀ b, P (P b) = P b)
    (hr : LinearMap.range P = LinearMap.range E)
    (hk : LinearMap.ker P = LinearMap.ker L) :
    P = proj E L M := by
  apply proj_unique E L M hleft hright P
  · intro a
    have hmem : E a ∈ LinearMap.range P := by
      rw [hr]; exact LinearMap.mem_range.mpr ⟨a, rfl⟩
    obtain ⟨y, hy⟩ := LinearMap.mem_range.mp hmem
    rw [← hy, hidem]
  · intro k hkL
    have hmem : k ∈ LinearMap.ker P := by
      rw [hk]; exact LinearMap.mem_ker.mpr hkL
    exact LinearMap.mem_ker.mp hmem

end Linear

section Algebra

variable {R : Type*} [Ring R]

-- Scope: exact conjugation identity.  If `v` is a left inverse of `1 + U`, then
-- `v a (1+U) = a + [a,U] + (terms containing U at least twice)`.  The remainder is the
-- explicit sum `U(-a)U + vUU(a(1+U))`.  Hence it lies in `I²` for any two-sided ideal
-- `I` containing `U`.
theorem conj_expansion (a U v : R) (hv : v * (1 + U) = 1) :
    v * a * (1 + U) =
      a + (a * U - U * a) + (U * (-a) * U + v * U * U * (a * (1 + U))) := by
  have h1 : v = 1 - v * U := by
    calc v = v * (1 + U) - v * U := by noncomm_ring
      _ = 1 - v * U := by rw [hv]
  have h2 : v * U = U - v * U * U := by
    calc v * U = v * (1 + U) * U - v * U * U := by noncomm_ring
      _ = U - v * U * U := by rw [hv, one_mul]
  have hv' : v = 1 - U + v * U * U := by
    calc v = 1 - v * U := h1
      _ = 1 - (U - v * U * U) := by rw [← h2]
      _ = 1 - U + v * U * U := by noncomm_ring
  calc v * a * (1 + U) = (1 - U + v * U * U) * a * (1 + U) := by rw [← hv']
    _ = a + (a * U - U * a) + (U * (-a) * U + v * U * U * (a * (1 + U))) := by
      noncomm_ring

-- Scope: square-zero formulation.  With a central `ε` satisfying `ε² = 0` and `U = ε u`,
-- `1 + U` is invertible with inverse `1 - U`, and conjugation changes `a` exactly by
-- `ε [a,u] = [a,U]`.
theorem conj_square_zero (ε u a : R) (hc : ∀ x, ε * x = x * ε) (hε : ε * ε = 0) :
    (1 - ε * u) * (1 + ε * u) = 1 ∧ (1 + ε * u) * (1 - ε * u) = 1 ∧
      (1 - ε * u) * a * (1 + ε * u) = a + ε * (a * u - u * a) := by
  have key : ε * u * (ε * u) = 0 := by
    calc ε * u * (ε * u) = ε * (u * ε) * u := by noncomm_ring
      _ = ε * (ε * u) * u := by rw [← hc u]
      _ = (ε * ε) * u * u := by noncomm_ring
      _ = 0 := by rw [hε]; simp
  have k2 : ε * u * a * (ε * u) = 0 := by
    calc ε * u * a * (ε * u) = ε * u * (a * ε) * u := by noncomm_ring
      _ = ε * u * (ε * a) * u := by rw [← hc a]
      _ = ε * (u * ε) * a * u := by noncomm_ring
      _ = ε * (ε * u) * a * u := by rw [← hc u]
      _ = (ε * ε) * u * a * u := by noncomm_ring
      _ = 0 := by rw [hε]; simp
  have k3 : a * (ε * u) = ε * (a * u) := by
    calc a * (ε * u) = (a * ε) * u := by noncomm_ring
      _ = (ε * a) * u := by rw [← hc a]
      _ = ε * (a * u) := by noncomm_ring
  refine ⟨?_, ?_, ?_⟩
  · calc (1 - ε * u) * (1 + ε * u) = 1 - ε * u * (ε * u) := by noncomm_ring
      _ = 1 := by rw [key, sub_zero]
  · calc (1 + ε * u) * (1 - ε * u) = 1 - ε * u * (ε * u) := by noncomm_ring
      _ = 1 := by rw [key, sub_zero]
  · calc (1 - ε * u) * a * (1 + ε * u)
        = a + a * (ε * u) - ε * u * a - ε * u * a * (ε * u) := by noncomm_ring
      _ = a + ε * (a * u) - ε * u * a - 0 := by rw [k3, k2]
      _ = a + ε * (a * u - u * a) := by noncomm_ring

end Algebra

end PerverseNormalize

#print axioms PerverseNormalize.isCompl_range_ker
#print axioms PerverseNormalize.correction_spec
#print axioms PerverseNormalize.correction_unique
#print axioms PerverseNormalize.proj_unique
#print axioms PerverseNormalize.proj_unique'
#print axioms PerverseNormalize.conj_expansion
#print axioms PerverseNormalize.conj_square_zero
