module

public import Nilsson.FiniteCycleAlternating
public import Nilsson.FiniteCycleOrthonormal
public import Nilsson.FiniteCycleCoefficients
public import Nilsson.FiniteCycleComparison
public import Mathlib.RingTheory.TensorProduct.Finite

/-! # Computing finite cycle ranks from the actual joint invariant spaces -/

@[expose] public section
noncomputable section
namespace Nilsson.FiniteCycle.Exterior

open Finset Module
open scoped TensorProduct Classical

variable {K E I Γ : Type*} [Field K] [CharZero K] [AddCommGroup E] [Module K E]
    [Fintype I] [Monoid Γ]

theorem split_rank {J R : Type*} [Fintype J] [AddCommGroup R] [Module ℚ R]
    [FiniteDimensional ℚ R] (V : J → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    (split : (K ⊗[ℚ] R) ≃ₗ[K] (∀ i, V i)) :
    finrank ℚ R = ∑ i, finrank K (V i) := by
  have : ∀ i, Module.Finite K (V i) := by
    intro i
    apply Module.Finite.of_surjective ((LinearMap.proj i).comp split.toLinearMap)
    intro x
    obtain ⟨y,hy⟩ := split.surjective (Pi.single i x)
    refine ⟨y,?_⟩
    change split y i = x
    rw [hy,Pi.single_eq_same]
  rw [← finrank_pi_fintype,← split.finrank_eq,finrank_baseChange]

variable {B : Form K E} {p : ℕ → ℕ} {t : ℕ}
    {R : Type*} [AddCommGroup R] [Module ℚ R] [FiniteDimensional ℚ R]

theorem even_rank {u : Basis I K E} (A : Orthonormal B u)
    {Q : EvenIndex t → Type*} [∀ i, AddCommGroup (Q i)] [∀ i, Module K (Q i)]
    (ρ : ∀ i, Γ →* End K (Q i))
    (split : (K ⊗[ℚ] R) ≃ₗ[K] (∀ i, jointTwo B (ρ i) (Fin i.1.val) (Fin i.2.val)))
    (diag : ∀ i, finrank K (coeff (ρ (i,i))) = p (t-i.val)) :
    finrank ℚ R = cut p (Fintype.card I) t := by
  rw [split_rank (K:=K) (J:=EvenIndex t) (fun i => ↥(jointTwo B (ρ i) (Fin i.1.val) (Fin i.2.val))) split,Fintype.sum_prod_type,cut_eq]
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single_of_mem i (mem_univ i)]
  · rw [(jointTwoEquiv B _ _ _).finrank_eq,A.orthogonal,diag]
    simp
  intro j _ hj
  rw [(jointTwoEquiv B _ _ _).finrank_eq,A.orthogonal]
  exact ite_eq_right (fun h => hj (Fin.ext h.1.symm))

theorem odd_rank {u : Basis (I × Bool) K E} (A : Darboux B u)
    {Q : Fin (2*t+1) → Type*} [∀ i, AddCommGroup (Q i)] [∀ i, Module K (Q i)]
    (ρ : ∀ i, Γ →* End K (Q i))
    (split : (K ⊗[ℚ] R) ≃ₗ[K] (∀ i, jointOne B (ρ i) (Fin i.val)))
    (even : ∀ i, Even i.val → finrank K (coeff (ρ i)) = p (t-i.val/2)) :
    finrank ℚ R = cut p (Fintype.card I) t := by
  rw [split_rank (K:=K) (J:=Fin (2*t+1)) (fun i => ↥(jointOne B (ρ i) (Fin i.val))) split,cut_odd]
  apply sum_congr rfl
  intro i _
  rw [(jointOneEquiv B _ _).finrank_eq,A.symplectic]
  split
  next h =>
    obtain ⟨k,_,hk⟩ := h
    exact even i ⟨k,by omega⟩
  rfl

end Nilsson.FiniteCycle.Exterior

#print axioms Nilsson.FiniteCycle.Exterior.even_rank
#print axioms Nilsson.FiniteCycle.Exterior.odd_rank
