module

public import Nilsson.RecognitionRows
public import Mathlib.Algebra.CharZero.Infinite
public import Nilsson.RecognitionDifference

/-! Reduction from geometric points to the universal equations for a
vector in a representation. The independent-copy identity is supplied
by multiplying one group element by the inverse of the other. -/
@[expose] public section
noncomputable section
namespace Nilsson.Recognition
open Module
open scoped TensorProduct

variable {K A B J : Type*} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B]
variable [Fintype J] (d : J → A)

def Independent (K : Type*) [Field K] [Algebra K A] : Prop :=
  ∀ x : J → K, ∃ (f : A →ₐ[K] A ⊗[K] A) (y : J → A ⊗[K] A),
    row d x ⊗ₜ[K] (1:A) - (1:A) ⊗ₜ[K] row d x = ∑ i, y i * f (d i)

variable [CharZero K]

theorem reduce_bound (hi : Independent d K) (m : ℕ) (hm : 0 < m)
    (h : Bound d K (m+1)) : Bound d K m := by
  intro x
  apply difference K hm (h x)
  obtain ⟨f,y,e⟩ := hi x
  rw [e]
  exact change_rows d h f y

theorem reduced (hi : Independent d K) (hd : ∀ i, IsNilpotent (d i)) : ∀ i, d i = 0 := by
  obtain ⟨n,h⟩ := some_bound d K hd
  induction n with
  | zero => exact row_zero d h
  | succ n ih => exact ih (reduce_bound d hi _ (Nat.succ_pos n) h)

end Nilsson.Recognition

