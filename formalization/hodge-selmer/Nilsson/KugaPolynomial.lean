module

public import Nilsson.KugaEnd
public import Nilsson.KugaFour
public import Nilsson.ZariskiConjugates

/-! Polynomial descent of Ad(u) along the orthogonal action.
It suffices to check this on the three kinds of algebra generators. -/
@[expose] public section
noncomputable section
namespace Nilsson.Kuga
open CliffordAlgebra Module LinearMap

variable {K T : Type*} [Field K] [CharZero K] [AddCommGroup T] [Module K T]
    [FiniteDimensional K T] (Q : QuadraticForm K T) (hn : Regular Q)

local notation "C" => CliffordAlgebra Q
local notation "Aut" => (C ≃ₗ[K] C)

variable (u v : CliffordAlgebra Q ≃ₗ[K] CliffordAlgebra Q)

variable (D : CliffordAlgebra Q ≃ₗ[K] Dual K (CliffordAlgebra Q))
open MatrixClosure
attribute [local instance] finite

def Rel (a : C ≃ₗ[K] C) (g : T ≃ₗ[K] T) : Prop :=
  Compatible Q a D.toLinearMap ∧ Action Q a g

omit [CharZero K] [FiniteDimensional K T] in
theorem test_left (t : T) : Tested (Rel Q D) (left Q t) := by
  intro x l
  let f : Dual K T := l.comp ((mulRight K x).comp (ι Q))
  refine ⟨entry t f,entry_mem _ _,?_⟩
  intro a g r
  change l (a.conj (left Q t) x) = _
  rw [r.2 t]
  rfl

omit [CharZero K] [FiniteDimensional K T] in
theorem test_right (y : C) : Tested (Rel Q D) (mulRight K y) := by
  intro x l
  refine ⟨_,(poly K T).algebraMap_mem (l (x * y)),?_⟩
  intro a g r
  change l (a.conj (mulRight K y) x) = l (x * y)
  rw [LinearEquiv.conj_apply_apply,mulRight_apply,r.1.right,LinearEquiv.apply_symm_apply]

omit [CharZero K] [FiniteDimensional K T] in
theorem test_grade : Tested (Rel Q D) (involute.toLinearMap : End K C) := by
  intro x l
  refine ⟨_,(poly K T).algebraMap_mem (l (involute x)),?_⟩
  intro a g r
  change l (a (involute (a.symm x))) = l (involute x)
  rw [r.1.parity,LinearEquiv.apply_symm_apply]

include hn in
theorem all_conjugates (X : End K C) : Tested (Rel Q D) X := by
  change X ∈ operators (Rel Q D)
  rw [end_full Q (operators (Rel Q D)) (test_left Q D) (test_right Q D) (test_grade Q D) hn]
  trivial

include hn in
theorem quadratics :
    ∀ f ∈ entries K C, ∀ h ∈ entries K C, f * h ∈ factors (Rel Q D) := by
  rintro f ⟨x,l,rfl⟩ h ⟨y,d,rfl⟩
  obtain ⟨z,rfl⟩ := (flipped D).surjective d
  let X := (D y).smulRight x
  obtain ⟨p,hp,e⟩ := all_conjugates Q hn D X z l
  refine ⟨p,hp,?_⟩
  intro a g r
  have hd : D (a y) z = D y (a.symm z) := by
    have he := r.1.polar y (a.symm z)
    rwa [LinearEquiv.apply_symm_apply] at he
  change l (a x) * D (a y) z = _
  rw [← e a g r]
  change _ = l (a ((D y (a.symm z)) • x))
  rw [map_smul,map_smul,smul_eq_mul,← hd,mul_comm]

end Nilsson.Kuga
