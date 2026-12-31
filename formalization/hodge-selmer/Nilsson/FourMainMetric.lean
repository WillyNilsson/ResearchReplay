module

public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

/-! # The real polarization from a compact-form metric -/

@[expose] public section
noncomputable section
namespace Nilsson.FourMain

open Module

variable {E D F : Type*} [AddCommGroup E] [Module ℝ E]

/-- Linear constraints defining the admissible polarizations.
Lie invariance is phrased using the negative right operator. -/
structure Constraints (E D F : Type*) [AddCommGroup E] [Module ℝ E] where
  ρ : D → Module.End ℝ E
  a : F → Module.End ℝ E
  c : F → F

namespace Constraints
variable (A : Constraints E D F)

def Solves (ψ : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) : Prop :=
  (∀ x y, ψ x y = -ψ y x) ∧
  (∀ t x y, ψ (A.ρ t x) y = ψ x (-A.ρ t y)) ∧
  (∀ t x y, ψ (A.a t x) y = ψ x (A.a (A.c t) y))

/-- Once J is a sum of the Lie and imaginary scalar terms, all
solutions are J-invariant. -/
theorem invariant {ψ : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (h : A.Solves ψ)
    (J : Module.End ℝ E) (sq : ∀ x, J (J x) = -x)
    (d : D) (f : F) (imag : ∀ x, A.a (A.c f) x = -A.a f x)
    (decomp : ∀ x, J x = A.ρ d x + A.a f x) :
    ∀ x y, ψ (J x) (J y) = ψ x y := by
  have he (x y : E) : ψ (J x) y = ψ x (-J y) := by
    rw [decomp,decomp,map_add,LinearMap.add_apply,h.2.1,h.2.2,imag,← map_add,neg_add]
  intro x y
  rw [he,sq,neg_neg]

/-- Lie operators and the anti-invariant scalar operators span
the possible generators J over the reals. Only the individual
operators, not their real coefficients, need be rational. -/
def skewSpace (ψ : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) : Submodule ℝ (Module.End ℝ E) where
  carrier := {f | ∀ x y, ψ (f x) y = ψ x (-f y)}
  zero_mem' := by simp
  add_mem' {f g} hf hg := by
    intro x y
    rw [LinearMap.add_apply,LinearMap.add_apply,map_add,LinearMap.add_apply,
      hf x y,hg x y,← map_add,neg_add]
  smul_mem' a f hf := by
    intro x y
    rw [LinearMap.smul_apply,LinearMap.smul_apply,map_smul ψ,
      LinearMap.smul_apply,hf x y,← smul_neg,map_smul]

def generators : Set (Module.End ℝ E) :=
  Set.range A.ρ ∪ Set.range (fun t => A.a t - A.a (A.c t))

theorem invariant_span (invol : ∀ t, A.c (A.c t) = t)
    {ψ : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (h : A.Solves ψ)
    (J : Module.End ℝ E) (sq : ∀ x, J (J x) = -x)
    (hj : J ∈ Submodule.span ℝ A.generators) :
    ∀ x y, ψ (J x) (J y) = ψ x y := by
  have he : Submodule.span ℝ A.generators ≤ skewSpace ψ := by
    apply Submodule.span_le.mpr
    rintro _ (⟨t,rfl⟩|⟨t,rfl⟩)
    · exact h.2.1 t
    intro x y
    rw [LinearMap.sub_apply,LinearMap.sub_apply,map_sub,LinearMap.sub_apply,
      h.2.2,h.2.2,invol,neg_sub,map_sub]
  intro x y
  have hk : ψ (J x) (J y) = ψ x (-J (J y)) := he hj x (J y)
  rwa [sq,neg_neg] at hk

end Constraints

/-- These identities come from averaging and the Cartan involution.
J has square −1 on the chosen weight-one module. -/
structure Metric (A : Constraints E D F) (J : Module.End ℝ E) where
  b : E →ₗ[ℝ] E →ₗ[ℝ] ℝ
  sym : ∀ x y, b x y = b y x
  pos : ∀ x, x ≠ 0 → 0 < b x x
  sq : ∀ x, J (J x) = -x
  skew : ∀ x y, b (J x) y = -b x (J y)
  θ : D → D
  cartan : ∀ t x y, b (A.ρ (θ t) x) y = -b x (A.ρ t y)
  conj : ∀ t x, J (A.ρ t x) = A.ρ (θ t) (J x)
  adj : ∀ t x y, b (A.a t x) y = b x (A.a (A.c t) y)
  comm : ∀ t x, J (A.a t x) = A.a t (J x)

namespace Metric
variable {A : Constraints E D F} {J : Module.End ℝ E} (M : Metric A J)

def ψ : E →ₗ[ℝ] E →ₗ[ℝ] ℝ := M.b.comp J

theorem solves : A.Solves M.ψ := by
  refine ⟨?_,?_,?_⟩
  · intro x y
    change M.b (J x) y = -M.b (J y) x
    rw [M.skew,M.sym x]
  · intro t x y
    change M.b (J (A.ρ t x)) y = M.b (J x) (-A.ρ t y)
    rw [M.conj,M.cartan,map_neg]
  · intro t x y
    change M.b (J (A.a t x)) y = M.b (J x) (A.a (A.c t) y)
    rw [M.comm,M.adj]

theorem positive (x : E) (hx : x ≠ 0) : 0 < M.ψ x (J x) := by
  apply M.pos (J x)
  intro h0
  have h := M.sq x
  rw [h0,map_zero] at h
  exact hx (neg_eq_zero.mp h.symm)

theorem alternating (x : E) : M.ψ x x = 0 := by
  have := M.solves.1 x x
  linarith

end Metric
end Nilsson.FourMain

#print axioms Nilsson.FourMain.Constraints.invariant
#print axioms Nilsson.FourMain.Metric.solves
#print axioms Nilsson.FourMain.Metric.positive
