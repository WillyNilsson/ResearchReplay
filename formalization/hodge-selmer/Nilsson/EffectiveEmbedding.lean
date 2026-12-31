module

public import Nilsson.EffectiveCentral
public import Mathlib.Algebra.Algebra.Rat

/-!
# The irreducible case of Proposition ef, from the extreme-line input

The two fields distinguish the rational evaluation from the
calculation on scalar extension. The proof uses the CM realization
input only after checking both effectivity and trivial derived action.
-/

@[expose] public section
noncomputable section
namespace Nilsson.Effective

open scoped TensorProduct
open Summand

variable {K P U G S A B : Type*} [Field K] [CharZero K]
    [AddCommGroup P] [Module ℚ P] [AddCommGroup U] [Module ℚ U]
    [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B]
    {ρ : G → P ≃ₗ[ℚ] P} {σ : G → U ≃ₗ[ℚ] U} {ι : S → G}
    {α : G → A →ₗ[ℚ] A} {β : G → B →ₗ[ℚ] B}

theorem scalar_nonzero {E E' : Type*} [AddCommGroup E] [Module ℚ E] [Zero E']
    (C : Submodule ℚ E) (extend : (K ⊗[ℚ] C) → E')
    (zero : extend 0 = 0) (onto : Function.Surjective extend)
    (witness : ∃ f : E', f ≠ 0) : C ≠ ⊥ := by
  intro h
  obtain ⟨f,hf⟩ := witness
  obtain ⟨t,rfl⟩ := onto f
  have ht : t = 0 := by
    clear hf
    induction t using TensorProduct.inductionOn with
    | tmul x c =>
      have hc : c = 0 := Subtype.ext (show c.val = 0 from by
        have hh : c.val ∈ (⊥ : Submodule ℚ E) := h.le c.property
        rw [Submodule.mem_bot] at hh
        exact hh)
      rw [hc,TensorProduct.tmul_zero]
    | add x y hx hy => rw [hx,hy,zero_add]
  exact hf (by rw [ht,zero])

variable {E F T I : Type*} [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F]
    {δ : T → E →ₗ[K] E} {η : T → F →ₗ[K] F}

/-- Scalar extension of P and U has the indicated Hodge types and
the indicated derived representation. Only preservation of zero and
surjectivity are needed of the scalar extension map on intertwiners.
The CM input supplies a split source in degree w−d. -/
theorem ef (N : Normal ρ σ ι)
    (simple : Simple (action σ) ⊤)
    (sem : Semisimple (product (action ρ) N.conjugation))
    (left : Summand (action ρ) α)
    (extend : (K ⊗[ℚ] central ρ σ ι) → homSpace δ η)
    (zero : extend 0 = 0) (onto : Function.Surjective extend)
    (matching : ∃ f : homSpace δ η, f ≠ 0)
    (PX : Grading K E) (UX : Grading K F) (effective : IsEffective UX)
    (d : ℕ) (parts : I → Submodule K E)
    (decomp : (⨆ i, parts i) = ⊤) (irreducible : ∀ i, Simple δ (parts i))
    (extremes : ∀ (f : homSpace δ η) i, ¬ parts i ≤ LinearMap.ker f.val →
      (∃ x ∈ parts i, x ∈ PX d 0 ∧ x ≠ 0) ∧ (∃ y ∈ parts i, y ∈ PX 0 d ∧ y ≠ 0))
    (cm : (∀ s, N.conjugation (ι s) = LinearMap.id) →
      (∀ f : homSpace δ η, f ≠ 0 → ∀ a b, Homogeneous PX UX f.val a b → 0 ≤ a ∧ 0 ≤ b) →
      Nonempty (Summand N.conjugation β)) :
    Nonempty (Summand (action σ) (product α β)) := by
  have hn := scalar_nonzero _ extend zero onto matching
  have hh (f : homSpace δ η) (hf : f ≠ 0) (a b : ℤ)
      (ht : Homogeneous PX UX f.val a b) : 0 ≤ a ∧ 0 ≤ b :=
    effective_hom PX UX effective d parts decomp irreducible (σ := η)
      (f := f.val) f.property (fun e => hf (Subtype.ext e)) (extremes f) ht
  obtain ⟨right⟩ := cm N.trivial hh
  exact ⟨realize _ N.conjugation hn N.evaluate simple sem left right⟩

end Nilsson.Effective

#print axioms Nilsson.Effective.scalar_nonzero
#print axioms Nilsson.Effective.ef
