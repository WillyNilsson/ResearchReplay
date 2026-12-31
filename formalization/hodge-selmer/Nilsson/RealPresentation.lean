module

public import Nilsson.RealPositive

/-!
# Descending complete contractions to a real invariant character

A is the rational algebra of contractions in the standard models.
P is the real invariant ring. Expand a real polynomial after
complexification and take the real parts of its coefficients.
Contractions have rational coefficients in those coordinates.
Their values on the original tensors followed by χ therefore extend
from A to P, independently of all linear relations over ℝ.
-/

@[expose] public section
noncomputable section
namespace Nilsson.Compact

open Finsupp

variable {ι A P : Type*} [CommRing A] [Algebra ℚ A] [CommRing P] [Algebra ℝ P]

def extend (f : (ι →₀ ℚ) →ₗ[ℚ] ℝ) : (ι →₀ ℝ) →ₗ[ℝ] ℝ :=
  Finsupp.linearCombination ℝ (fun i => f (Finsupp.single i 1))

theorem extend_cast (f : (ι →₀ ℚ) →ₗ[ℚ] ℝ) (x : ι →₀ ℚ) :
    extend f (Finsupp.mapRange.linearMap (Algebra.linearMap ℚ ℝ) x) = f x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
  | single i q =>
    have he : Finsupp.mapRange.linearMap (Algebra.linearMap ℚ ℝ) (single i q) =
        single i (q:ℝ) := by
      exact Finsupp.mapRange_single (hf := map_zero (Algebra.linearMap ℚ ℝ))
    rw [he, extend, Finsupp.linearCombination_single, smul_eq_mul]
    conv_rhs => rw [← mul_one q, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, Rat.smul_def]

structure Presentation (A P ι : Type*) [CommRing A] [Algebra ℚ A]
    [CommRing P] [Algebra ℝ P] where
  model : A →+* P
  span : Submodule.span ℝ (Set.range model) = ⊤
  coords : A →ₗ[ℚ] (ι →₀ ℚ)
  faithful : Function.Injective coords
  coefficients : P →ₗ[ℝ] (ι →₀ ℝ)
  compatible : ∀ a i, coefficients (model a) i = (coords a i : ℝ)

namespace Presentation

variable (C : Presentation A P ι)

theorem linear (ψ : A →+* ℝ) : ∃ f : P →ₗ[ℝ] ℝ, ∀ a, f (C.model a) = ψ a := by
  obtain ⟨g,hg⟩ := C.coords.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr C.faithful)
  let ψ' : A →ₗ[ℚ] ℝ := ψ.toAddMonoidHom.toRatLinearMap
  refine ⟨(extend (ψ'.comp g)).comp C.coefficients, fun a => ?_⟩
  have he : C.coefficients (C.model a) =
      Finsupp.mapRange.linearMap (Algebra.linearMap ℚ ℝ) (C.coords a) := by
    ext i
    exact C.compatible a i
  rw [LinearMap.comp_apply, he, extend_cast, LinearMap.comp_apply]
  have ha : g (C.coords a) = a := LinearMap.congr_fun hg a
  rw [ha]
  rfl

theorem on_span (f g : P →ₗ[ℝ] ℝ) (h : ∀ a, f (C.model a) = g (C.model a)) :
    f = g := by
  apply LinearMap.ext
  intro x
  have hx : x ∈ Submodule.span ℝ (Set.range C.model) := by rw [C.span]; trivial
  induction hx using Submodule.span_induction with
  | mem _ hy => obtain ⟨a,rfl⟩ := hy; exact h a
  | zero => simp
  | add u v _ _ hu hv => rw [map_add, map_add, hu, hv]
  | smul a u _ hu => rw [map_smul, map_smul, hu]

theorem multiplicative (f : P →ₗ[ℝ] ℝ) (ψ : A →+* ℝ)
    (h : ∀ a, f (C.model a) = ψ a) (x y : P) : f (x*y) = f x * f y := by
  have hm : ∀ a z, f (C.model a * z) = f (C.model a) * f z := by
    intro a z
    have he := C.on_span (f.comp (LinearMap.mul ℝ P (C.model a))) ((f (C.model a)) • f)
    apply LinearMap.congr_fun (he ?_) z
    intro b
    change f (C.model a * C.model b) = f (C.model a) * f (C.model b)
    rw [← map_mul, h, h, h, map_mul]
  have he := C.on_span (f.comp (LinearMap.mul ℝ P y)) ((f y) • f)
  rw [mul_comm x y, mul_comm (f x)]
  apply LinearMap.congr_fun (he ?_) x
  intro a
  change f (y * C.model a) = f y * f (C.model a)
  rw [mul_comm, hm, mul_comm]

/-- The extension is an algebra homomorphism, uniquely determined by the
prescribed values on contractions. -/
theorem descend (ψ : A →+* ℝ) : ∃! φ : P →ₐ[ℝ] ℝ, ∀ a, φ (C.model a) = ψ a := by
  obtain ⟨f,h⟩ := C.linear ψ
  have ho : f 1 = 1 := by rw [← map_one C.model, h, map_one]
  let φ : P →ₐ[ℝ] ℝ := {
    toFun := f
    map_zero' := map_zero f
    map_add' := map_add f
    map_mul' := C.multiplicative f ψ h
    map_one' := ho
    commutes' := fun r => by
      rw [Algebra.algebraMap_eq_smul_one, map_smul, ho, Algebra.algebraMap_eq_smul_one] }
  refine ⟨φ,h,fun g hg => ?_⟩
  ext x
  exact LinearMap.congr_fun (C.on_span g.toLinearMap f (fun a => (hg a).trans (h a).symm)) x

end Presentation
end Nilsson.Compact

#print axioms Nilsson.Compact.Presentation.descend
