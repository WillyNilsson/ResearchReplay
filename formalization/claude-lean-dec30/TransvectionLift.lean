import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Transvection lifts (Nilsson, §2 and §6)

This file covers the module-theoretic core of the change-of-extension argument
over an arbitrary commutative ring `R` and `R`-module `M`.

* §2: for `φ : M →ₗ[R] R` and `x a : M`, put `v = φ x • a - φ a • x`.
  Then `φ v = 0`, the map `N y = φ y • v` satisfies `N ∘ N = 0`, and `I + N`
  is a linear equivalence with inverse `I - N`.
  There is also a reduction formula for any linear map `π : M → M'` with
  `φ a • π x = 0`.
* §6: the pair alignment. From the four evaluations of the linear forms and
  `y = x + t • d`, we build two transvections `E₁, E₂`. The composite
  `E₂⁻¹ ∘ E₁` sends `x` to `y`, and every one of these maps is the identity
  modulo `t`. This is stated elementwise as `E z - z = t • w` for some `w`.

Scheme-theoretic inputs from the manuscript are not formalized here. These are
the gluing, the general-position choice of `b`, and the existence of `φ, ψ`.
They enter only as hypotheses on the given data.
-/

namespace TransvectionLift

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

/-- A rank-one map `y ↦ f y • v` with `f v = 0` squares to zero. -/
theorem smulRight_comp_self (f : M →ₗ[R] R) (v : M) (hv : f v = 0) :
    (f.smulRight v).comp (f.smulRight v) = 0 := by
  ext y
  simp [LinearMap.smulRight_apply, hv]

/-- `I + N` as a linear equivalence when `N ∘ N = 0`. Its inverse is `I - N`. -/
def unipEquiv (N : M →ₗ[R] M) (hN : N.comp N = 0) : M ≃ₗ[R] M :=
  LinearEquiv.ofLinear (LinearMap.id + N) (LinearMap.id - N)
    (by
      ext y
      have h : N (N y) = 0 := by
        show (N.comp N) y = 0
        rw [hN, LinearMap.zero_apply]
      simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply,
        LinearMap.id_apply, map_sub, h]
      abel)
    (by
      ext y
      have h : N (N y) = 0 := by
        show (N.comp N) y = 0
        rw [hN, LinearMap.zero_apply]
      simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply,
        LinearMap.id_apply, map_add, h]
      abel)

theorem unipEquiv_apply (N : M →ₗ[R] M) (hN : N.comp N = 0) (y : M) :
    unipEquiv N hN y = y + N y := by
  simp only [unipEquiv, LinearEquiv.ofLinear_apply, LinearMap.add_apply, LinearMap.id_apply]

theorem unipEquiv_symm_apply (N : M →ₗ[R] M) (hN : N.comp N = 0) (y : M) :
    (unipEquiv N hN).symm y = y - N y := by
  simp only [unipEquiv, LinearEquiv.ofLinear_symm_apply, LinearMap.sub_apply,
    LinearMap.id_apply]

/-! ### §2: the lifted summand -/

/-- The vector factor `v = φ(x) a - φ(a) x`. -/
def vec (φ : M →ₗ[R] R) (x a : M) : M := φ x • a - φ a • x

/-- `φ` kills the vector factor. -/
theorem phi_vec (φ : M →ₗ[R] R) (x a : M) : φ (vec φ x a) = 0 := by
  simp only [vec, map_sub, map_smul, smul_eq_mul]
  ring

/-- `N y = φ(y) • v`. -/
def nilp (φ : M →ₗ[R] R) (x a : M) : M →ₗ[R] M := φ.smulRight (vec φ x a)

theorem nilp_apply (φ : M →ₗ[R] R) (x a y : M) : nilp φ x a y = φ y • vec φ x a := rfl

/-- `N² = 0`. -/
theorem nilp_sq (φ : M →ₗ[R] R) (x a : M) : (nilp φ x a).comp (nilp φ x a) = 0 :=
  smulRight_comp_self φ (vec φ x a) (phi_vec φ x a)

/-- The transvection `I + N` as a linear automorphism. -/
def transv (φ : M →ₗ[R] R) (x a : M) : M ≃ₗ[R] M :=
  unipEquiv (nilp φ x a) (nilp_sq φ x a)

-- Scope: §2, the lifted summand. φ(v) = 0, N² = 0, and I + N is an
-- equivalence whose forward map is I + N and whose inverse is I - N.
theorem transv_main (φ : M →ₗ[R] R) (x a : M) :
    φ (vec φ x a) = 0 ∧ (nilp φ x a).comp (nilp φ x a) = 0 ∧
    (∀ y, transv φ x a y = y + φ y • vec φ x a) ∧
    (∀ y, (transv φ x a).symm y = y - φ y • vec φ x a) := by
  refine ⟨phi_vec φ x a, nilp_sq φ x a, fun y => ?_, fun y => ?_⟩
  · exact unipEquiv_apply _ _ y
  · exact unipEquiv_symm_apply _ _ y

-- Scope: §2, the reduction formula. Take any linear map π to another module
-- such that φ(a) kills π x. Then N reduces to the summand y ↦ φ(y) φ(x) π(a).
theorem nilp_reduce {M' : Type*} [AddCommGroup M'] [Module R M']
    (π : M →ₗ[R] M') (φ : M →ₗ[R] R) (x a : M) (h : φ a • π x = 0) (y : M) :
    π (nilp φ x a y) = φ y • φ x • π a ∧
    π (transv φ x a y) = π y + φ y • φ x • π a := by
  have h1 : π (nilp φ x a y) = φ y • φ x • π a := by
    rw [nilp_apply, map_smul, vec, map_sub, map_smul, map_smul, h, sub_zero]
  refine ⟨h1, ?_⟩
  rw [transv, unipEquiv_apply, map_add, h1]

/-! ### §6: pair alignment -/

-- Scope: §6, the pair alignment. Assume φ(x)=1, φ(b)=0, ψ(y)=1, ψ(b-d)=0 and
-- y = x + t d. Then E₁ = 1 + t b⊗φ and E₂ = 1 + t (b-d)⊗ψ are linear
-- automorphisms. Each sends its section to x + t b. The composite E₂⁻¹ ∘ E₁
-- sends x to y. E₁, E₂, E₂⁻¹ and the composite all act as the identity
-- modulo t M, stated elementwise.
theorem pair_alignment (t : R) (x b d y : M) (hy : y = x + t • d)
    (φ ψ : M →ₗ[R] R) (hφx : φ x = 1) (hφb : φ b = 0)
    (hψy : ψ y = 1) (hψb : ψ (b - d) = 0) :
    ∃ E₁ E₂ : M ≃ₗ[R] M,
      (∀ z, E₁ z = z + t • (φ z • b)) ∧
      (∀ z, E₂ z = z + t • (ψ z • (b - d))) ∧
      E₁ x = x + t • b ∧ E₂ y = x + t • b ∧
      (E₁.trans E₂.symm) x = y ∧
      (∀ z, ∃ w, E₁ z - z = t • w) ∧
      (∀ z, ∃ w, E₂ z - z = t • w) ∧
      (∀ z, ∃ w, E₂.symm z - z = t • w) ∧
      (∀ z, ∃ w, (E₁.trans E₂.symm) z - z = t • w) := by
  have h1 : φ (t • b) = 0 := by rw [map_smul, hφb, smul_zero]
  have h2 : ψ (t • (b - d)) = 0 := by rw [map_smul, hψb, smul_zero]
  let E₁ := unipEquiv (φ.smulRight (t • b)) (smulRight_comp_self φ _ h1)
  let E₂ := unipEquiv (ψ.smulRight (t • (b - d))) (smulRight_comp_self ψ _ h2)
  have hE₁ : ∀ z, E₁ z = z + t • (φ z • b) := by
    intro z
    show unipEquiv _ _ z = _
    rw [unipEquiv_apply, LinearMap.smulRight_apply, smul_comm (φ z) t b]
  have hE₂ : ∀ z, E₂ z = z + t • (ψ z • (b - d)) := by
    intro z
    show unipEquiv _ _ z = _
    rw [unipEquiv_apply, LinearMap.smulRight_apply, smul_comm (ψ z) t (b - d)]
  have hE₂s : ∀ z, E₂.symm z = z - t • (ψ z • (b - d)) := by
    intro z
    show (unipEquiv _ _).symm z = _
    rw [unipEquiv_symm_apply, LinearMap.smulRight_apply, smul_comm (ψ z) t (b - d)]
  have hx : E₁ x = x + t • b := by rw [hE₁, hφx, one_smul]
  have hyy : E₂ y = x + t • b := by
    rw [hE₂, hψy, one_smul, hy, smul_sub]
    abel
  have m₂s : ∀ z, ∃ w, E₂.symm z - z = t • w := by
    intro z
    refine ⟨-(ψ z • (b - d)), ?_⟩
    rw [hE₂s, smul_neg]
    abel
  have m₁ : ∀ z, ∃ w, E₁ z - z = t • w := by
    intro z
    refine ⟨φ z • b, ?_⟩
    rw [hE₁]
    abel
  refine ⟨E₁, E₂, hE₁, hE₂, hx, hyy, ?_, m₁, ?_, m₂s, ?_⟩
  · rw [LinearEquiv.trans_apply, hx, ← hyy, LinearEquiv.symm_apply_apply]
  · intro z
    refine ⟨ψ z • (b - d), ?_⟩
    rw [hE₂]
    abel
  · intro z
    obtain ⟨w₁, k₁⟩ := m₁ z
    obtain ⟨w₂, k₂⟩ := m₂s (E₁ z)
    refine ⟨w₂ + w₁, ?_⟩
    rw [LinearEquiv.trans_apply, smul_add, ← k₁, ← k₂]
    abel

end TransvectionLift

#print axioms TransvectionLift.transv_main
#print axioms TransvectionLift.nilp_reduce
#print axioms TransvectionLift.pair_alignment
