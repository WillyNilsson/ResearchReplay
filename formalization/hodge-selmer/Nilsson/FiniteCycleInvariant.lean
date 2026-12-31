module

public import Nilsson.FiniteCycleSectors

/-! # The finite comparison with just the graded splitting as input -/

@[expose] public section
noncomputable section
namespace Nilsson.FiniteCycle.Exterior

open Module
open scoped TensorProduct

/-- K is the splitting field. Γ acts on the complementary objects
indexed by the number of E slots in the two conventions.
R t is the projected rational numerical space in order 2t. -/
inductive Graded (K : Type*) [Field K] [CharZero K] (p : ℕ → ℕ)
    (v s : ℕ) (R : ℕ → Type) [∀ t, AddCommGroup (R t)]
    [∀ t, Module ℚ (R t)] : ℕ → Prop
  | orth (I E Γ : Type) [Fintype I] [AddCommGroup E] [Module K E] [Monoid Γ]
      (B : Form K E) (u : Basis I K E) (A : Orthonormal B u)
      (dim : Fintype.card I = v+s)
      (Q : ∀ t, EvenIndex t → Type) [∀ t i, AddCommGroup (Q t i)] [∀ t i, Module K (Q t i)]
      (ρ : ∀ t i, Γ →* End K (Q t i))
      (split : ∀ t, (K ⊗[ℚ] R t) ≃ₗ[K]
        (∀ i, jointTwo B (ρ t i) (Fin i.1.val) (Fin i.2.val)))
      (diag : ∀ t i, finrank K (coeff (ρ t (i,i))) = p (t-i.val)) :
      Graded K p v s R 1
  | symp (I E Γ : Type) [Fintype I] [AddCommGroup E] [Module K E] [Monoid Γ]
      (B : Form K E) (u : Basis (I × Bool) K E) (A : Darboux B u)
      (dim : 2*Fintype.card I = v+s) (parity : Even v)
      (Q : ∀ t, Fin (2*t+1) → Type) [∀ t i, AddCommGroup (Q t i)] [∀ t i, Module K (Q t i)]
      (ρ : ∀ t i, Γ →* End K (Q t i))
      (split : ∀ t, (K ⊗[ℚ] R t) ≃ₗ[K] (∀ i, jointOne B (ρ t i) (Fin i.val)))
      (even : ∀ t i, Even i.val → finrank K (coeff (ρ t i)) = p (t-i.val/2)) :
      Graded K p v s R 2

variable {K : Type*} [Field K] [CharZero K] {p : ℕ → ℕ} {a s v w : ℕ}
    {R S : ℕ → Type} [∀ t, AddCommGroup (R t)] [∀ t, Module ℚ (R t)]
    [∀ t, FiniteDimensional ℚ (R t)] [∀ t, AddCommGroup (S t)] [∀ t, Module ℚ (S t)]
    [∀ t, FiniteDimensional ℚ (S t)]

theorem Graded.series (d : Graded K p v s R a) :
    (a = 1 ∨ a = 2) ∧ a ∣ v ∧ a ∣ s ∧ ∀ t, finrank ℚ (R t) = cut p ((v+s)/a) t := by
  cases d with
  | orth I E Γ B u A dim Q ρ split diag =>
    refine ⟨Or.inl rfl,one_dvd _,one_dvd _,fun t => ?_⟩
    rw [even_rank A (ρ t) (split t) (diag t),dim,Nat.div_one]
  | symp I E Γ B u A dim parity Q ρ split even =>
    obtain ⟨k,hk⟩ := parity
    refine ⟨Or.inr rfl,⟨k,by omega⟩,⟨Fintype.card I-k,by omega⟩,fun t => ?_⟩
    rw [odd_rank A (ρ t) (split t) (even t),← dim,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

theorem finite {B : Prop} (hp : p 0 = 1) (hw : v < w) (hb : B ↔ s = 0)
    (d : Graded K p v s R a) (e : Graded K p w s S a) :
    Difference (fun t => finrank ℚ (R t)) (fun t => finrank ℚ (S t))
      ((v+s)/a+1) (v/a+1) B := by
  obtain ⟨ha,hv,hs,hd⟩ := d.series
  obtain ⟨_,hw',_,he⟩ := e.series
  refine first (u:=v/a) hp ?_ ?_ ?_ hd he
  · rcases ha with rfl|rfl <;> omega
  · exact Nat.div_le_div_right (Nat.le_add_right _ _)
  · rw [hb]
    rcases ha with rfl|rfl <;> omega

end Nilsson.FiniteCycle.Exterior

#print axioms Nilsson.FiniteCycle.Exterior.Graded.series
#print axioms Nilsson.FiniteCycle.Exterior.finite
