module

public import Nilsson.RealPresentation
public import Mathlib.Topology.Algebra.Order.Archimedean
public import Mathlib.Topology.Algebra.Ring.Real

/-!
# Positivity of averaged squares from rational tensor data

After applying the equivariant spanning theorem to the averaged
positive operator, its components are finite real combinations of
contractions with free legs. Their Gram entries are contractions.
The theorem here passes from the rational combinations to all real
combinations and to the value prescribed by the invariant character.
-/

@[expose] public section
noncomputable section
namespace Nilsson.Compact

open Finset RealBounds RealDet

variable {ι A P K : Type*} [CommRing A] [Algebra ℚ A] [CommRing P] [Algebra ℝ P]
    [Field K] [CharZero K] {G : Tests.System K}

def quad {k V I : Type*} [CommRing k] [AddCommGroup V] [Module k V] [Fintype I]
    (B : I → I → V) (x : I → k) : V := ∑ i, ∑ j, (x i * x j) • B i j

theorem quad_nonneg {I : Type*} [Fintype I] (B : I → I → ℝ)
    (h : ∀ u : I → ℚ, 0 ≤ quad B (fun i => (u i:ℝ))) (x : I → ℝ) :
    0 ≤ quad B x := by
  have hd : DenseRange (fun u : I → ℚ => fun i => (u i:ℝ)) :=
    DenseRange.piMap (f := fun _ => ((↑) : ℚ → ℝ)) (fun _ => Rat.denseRange_cast)
  refine hd.induction_on (p := fun v : I → ℝ => 0 ≤ quad B v) x
    (isClosed_le continuous_const ?_) h
  change Continuous (fun x : I → ℝ => quad B x)
  simp only [quad, smul_eq_mul]
  exact continuous_finsetSum _ (fun i _ => continuous_finsetSum _ fun j _ =>
    ((continuous_apply i).mul (continuous_apply j)).mul continuous_const)

/-- Each rational combination is the squared norm of an augmented
tensor on the original side. The Gram entries belong to A. -/
structure Component (origin : A →+* testAlgebra G) where
  I : Type
  [size : Fintype I]
  gram : I → I → A
  x : I → ℝ
  augmented : ∀ u : I → ℚ, AugmentedNorm G (origin (quad gram u)).val

namespace Component

variable {origin : A →+* testAlgebra G} (B : Component origin) (C : Presentation A P ι)

def value : P :=
  let := B.size
  quad (fun i j => C.model (B.gram i j)) B.x

theorem nonnegative (roots : ∀ r : K, ∃ t, t*t = r)
    (χ : testAlgebra G →+* ℝ) (φ : P →ₐ[ℝ] ℝ)
    (on_model : ∀ a, φ (C.model a) = χ (origin a)) :
    0 ≤ φ (B.value C) := by
  let := B.size
  let b := fun i j => χ (origin (B.gram i j))
  have hv : φ (B.value C) = quad b B.x := by
    simp only [value, quad, map_sum, map_smul, on_model, b]
  rw [hv]
  apply quad_nonneg
  intro u
  have h := augmented_square G roots (B.augmented u)
  have he : quad b (fun i => (u i:ℝ)) = χ (origin (quad B.gram u)) := by
    simp only [quad, b, smul_eq_mul, map_sum, map_rat_smul, Rat.smul_def, Rat.cast_mul]
  rw [he]
  exact h.nonnegative χ

end Component

/-- A Reynolds operator on a ring R of functions with invariant ring P.
The module law suffices to eliminate all invariant constraints. -/
structure Reynolds (P R : Type*) [CommRing P] [Algebra ℝ P] [CommRing R] [Algebra ℝ R] where
  incl : P →ₐ[ℝ] R
  av : R →ₗ[ℝ] P
  one : av 1 = 1
  invariant : ∀ f q, av (f * incl q) = av f * q

namespace Reynolds

variable {R : Type*} [CommRing R] [Algebra ℝ R]
    (D : Reynolds P R) (origin : A →+* testAlgebra G) (C : Presentation A P ι)

/-- Coordinates supplied by the equivariant decomposition of Bm(x)
in equation (averaged), for each polynomial f. -/
def Decomposes : Prop :=
  ∀ f : R, ∃ (n : ℕ) (B : Fin n → Component origin),
    D.av (f^2) = ∑ i, (B i).value C

/-- One invariant character with the prescribed contraction values
and a positive functional on all polynomial squares. -/
theorem averaged (roots : ∀ r : K, ∃ t, t*t = r)
    (χ : testAlgebra G →+* ℝ) (h : D.Decomposes origin C) :
    ∃ φ : P →ₐ[ℝ] ℝ, (∀ a, φ (C.model a) = χ (origin a)) ∧ ∀ f, 0 ≤ φ (D.av (f^2)) := by
  obtain ⟨φ,hφ,_⟩ := C.descend (χ.comp origin)
  refine ⟨φ,hφ,fun f => ?_⟩
  obtain ⟨n,B,he⟩ := h f
  rw [he,map_sum]
  exact sum_nonneg fun i _ => (B i).nonnegative C roots χ φ hφ

end Reynolds
end Nilsson.Compact

#print axioms Nilsson.Compact.quad_nonneg
#print axioms Nilsson.Compact.Reynolds.averaged
