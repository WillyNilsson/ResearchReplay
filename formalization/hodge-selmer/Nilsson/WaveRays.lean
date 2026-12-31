module

public import Nilsson.WaveBoundary
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! The restriction argument for hard Lefschetz with locally supported
classes. Each boundary ray has its own vector space and two operators. -/
@[expose] public section
noncomputable section
namespace Nilsson.Wave
open Module LinearMap
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Pullback carries simultaneous vanishing of the ray restrictions to
a class killed by a globally supported Lefschetz operator upstairs. -/
structure Detection {X : Axis V} {ψ : Pairing V} (P : Panel X ψ) (null : V → Prop)
    (U : Type*) [AddCommGroup U] [Module ℝ U] where
  model : Axis U
  pull : V →ₗ[ℝ] U
  inj : Function.Injective pull
  degree : ∀ b x, x ∈ P.G b → pull x ∈ model.G b
  kill : ∀ x, null x → model.E (pull x) = 0

variable {X : Axis V} {ψ : Pairing V} {P : Panel X ψ}

theorem Detection.detect {null : V → Prop} {U : Type*} [AddCommGroup U] [Module ℝ U]
    (c : Detection P null U) (n : ℕ) {x : V} (hx : x ∈ P.G (↑(n+1:ℕ)))
    (hz : null x) : x = 0 := by
  apply c.inj
  rw [map_zero]
  apply (c.model.hard (n+1)).injOn (c.degree _ _ hx) (zero_mem _)
  rw [← advance,c.kill _ hz,map_zero,map_zero]

/-- One ray with its two Lefschetz operators, restriction and Gysin map. -/
structure Ray {X : Axis V} {ψ : Pairing V} (P : Panel X ψ)
    (U : Type*) [AddCommGroup U] [Module ℝ U] where
  A : Axis U
  B : Axis U
  form : Pairing U
  hr : Polarized A B form
  R : V →ₗ[ℝ] U
  G : U →ₗ[ℝ] V
  nStep : ∀ x, R (X.E x) = A.E (R x)
  lStep : ∀ x, R (P.L x) = B.E (R x)
  nDeg : ∀ a x, x ∈ X.G a → R x ∈ A.G a
  lDeg : ∀ b x, x ∈ P.G b → R x ∈ B.G (b-1)
  gysin : ∀ x y, ψ x (G y) = form (R x) y

namespace Ray
variable {U : Type*} [AddCommGroup U] [Module ℝ U] (r : Ray P U)

theorem nPow (m : ℕ) (x : V) : r.R ((X.E^m) x) = (r.A.E^m) (r.R x) := by
  induction m with
  | zero => simp
  | succ m ih => rw [step_pow,r.nStep,ih,step_pow]

theorem lPow (n : ℕ) (x : V) : r.R ((P.L^n) x) = (r.B.E^n) (r.R x) := by
  induction n with
  | zero => simp
  | succ n ih => rw [step_pow,r.lStep,ih,step_pow]

theorem primitive (m n : ℕ) {x : V} (hx : x ∈ X.prim m)
    (hg : x ∈ P.G (↑(n+1:ℕ))) (he : (P.L^(n+1)) x = 0) :
    r.R x ∈ r.A.prim m ⊓ r.B.prim n := by
  refine ⟨⟨r.nDeg _ _ hx.1,mem_ker.mpr ?_⟩,⟨?_,mem_ker.mpr ?_⟩⟩
  · rw [← r.nPow,mem_ker.mp hx.2,map_zero]
  · have hh := r.lDeg _ _ hg
    rwa [show (↑(n+1:ℕ):ℤ)-1 = n by omega] at hh
  · rw [← r.lPow,he,map_zero]

def value (m n : ℕ) (x : V) := twist r.A r.B r.form m n (r.R x) (r.R x)

theorem compute (m n : ℕ) (x : V) :
    ψ x (r.G (r.R ((X.E^m) ((P.L^n) x)))) = r.value m n x := by
  rw [r.gysin,r.nPow,r.lPow]
  rfl

end Ray

section Boundary
variable {I : Type*} [Fintype I] {U : I → Type*}
variable [∀ i, AddCommGroup (U i)] [∀ i, Module ℝ (U i)]
variable (r : ∀ i, Ray P (U i)) (c : I → ℝ)

def Supported : Prop := ∀ x : V, P.L x = ∑ i, c i • (r i).G ((r i).R x)

theorem boundary_sum (hs : Supported r c) (m n : ℕ) (x : V) :
    ψ x ((X.E^m) ((P.L^(n+1)) x)) = ∑ i, c i * (r i).value m n x := by
  rw [step_pow,← inter _ _ P.commute.symm,hs,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,smul_eq_mul,(r i).compute]

theorem primitive_detect (hs : Supported r c) (hc : ∀ i, 0 < c i)
    (m n : ℕ) {x : V} (hx : x ∈ X.prim m) (hg : x ∈ P.G (↑(n+1:ℕ)))
    (he : (P.L^(n+1)) x = 0) : ∀ i, (r i).R x = 0 := by
  have hh (i : I) := (r i).primitive m n hx hg he
  have nonneg (i : I) (_ : i ∈ Finset.univ) : 0 ≤ c i * (r i).value m n x :=
    mul_nonneg (hc i).le (((r i).hr m n).nonneg _ (hh i))
  have eq := boundary_sum r c hs m n x
  rw [he,map_zero,map_zero] at eq
  have hz := (Finset.sum_eq_zero_iff_of_nonneg nonneg).mp eq.symm
  intro i
  by_contra e
  exact (mul_pos (hc i) (((r i).hr m n).pos _ (hh i) e)).ne' (hz i (Finset.mem_univ _))

variable {T : Type*} [AddCommGroup T] [Module ℝ T]

theorem primitive_injective (hs : Supported r c) (hc : ∀ i, 0 < c i)
    (d : Detection P (fun x => ∀ i, (r i).R x = 0) T) : P.PrimInjective := by
  intro m n x hx hg he
  cases n with
  | zero => simpa using he
  | succ n => exact d.detect n hg (primitive_detect r c hs hc m n hx hg he)

/-- The hard Lefschetz induction step of th:hl.
The hypothesis on the boundary spaces is joint primitive positivity.
The globally supported operator appears only on a detecting space upstairs. -/
theorem local_lefschetz [FiniteDimensional ℝ V]
    (hx : Compatible X ψ) (hp : Separates ψ) (hs : Supported r c) (hc : ∀ i, 0 < c i)
    (d : Detection P (fun x => ∀ i, (r i).R x = 0) T) :
    ∃ Y : Axis V, Y.G = P.G ∧ Y.E = P.L ∧ Compatible Y ψ ∧ Along X Y ∧ Along Y X :=
  P.complete hx hp (primitive_injective r c hs hc d)

end Boundary
end Nilsson.Wave
