module

public import Nilsson.FourSharpCircle
public import Mathlib.GroupTheory.Perm.Sign

/-! # The unbalanced determinant tensor and its strict length obstruction -/

@[expose] public section
noncomputable section
namespace Nilsson.FourSharp

open Finset Function Equiv
open scoped Classical

variable {K I : Type*} [Field K] {d : ℕ}

def alternating (K : Type*) [Field K] (u : Fin d → I) : Tensor K I (Fin d) :=
  fun x => ∑ σ : Perm (Fin d), if x = u ∘ σ then ((σ.sign : ℤ) : K) else 0

def point (K : Type*) [Field K] {U : Type} (z : U → I) : Tensor K I U :=
  fun x => if x = z then 1 else 0

def line (K : Type*) [Field K] {a : ℕ} (u : Fin d → I) (z : Fin a → I) :=
  tensor (alternating K u) (point K z)

theorem line_value (K : Type*) [Field K] {a : ℕ} (u : Fin d → I) (z : Fin a → I)
    (hu : Injective u) : line K u z (Sum.elim u z) = 1 := by
  change alternating K u u * point K z z = 1
  unfold alternating point
  rw [sum_eq_single_of_mem 1 (mem_univ 1)]
  · simp
  intro σ _ hn
  apply ite_eq_right
  intro h
  apply hn
  apply Equiv.ext
  intro i
  exact hu (congrFun h i).symm

theorem line_slots {a : ℕ} {u : Fin d → I} {z : Fin a → I} {x}
    (h : line K u z x ≠ 0) : ∃ σ : Perm (Fin d), x = Sum.elim (u ∘ σ) z := by
  obtain ⟨hl,hr⟩ := mul_ne_zero_iff.mp h
  obtain ⟨σ,_,hs⟩ := exists_ne_zero_of_sum_ne_zero hl
  have he : x ∘ Sum.inl = u ∘ σ := by
    by_contra hn
    exact hs (ite_eq_right hn)
  have he' : x ∘ Sum.inr = z := by
    by_contra hn
    exact hr (ite_eq_right hn)
  exact ⟨σ,by funext i; cases i with
    | inl i => exact congrFun he i
    | inr i => exact congrFun he' i⟩

namespace Labels
variable (L : Labels I d)

/-- A tested family in each length. These are necessary conditions
on Hodge tensors in an eigenbasis of the joint product. -/
def tested (K : Type*) [Field K] (b : ℕ) (U : Type) [Fintype U] (A : Tensor K I U) : Prop :=
  Fintype.card U ≤ b ∧ ∀ x, A x ≠ 0 → L.Invariant x

theorem unbalanced [Fintype I] {U : Type} [Fintype U] {A : Tensor K I U}
    {P D : I → I → K} (hp : Neutral L.total P) (hd : Neutral L.total D)
    (hdim : 0 < d) {b : ℕ}
    (h : Generated (L.tested K b) P D A)
    {x : U → I} (hx : A x ≠ 0) (hn : weight L.total x ≠ 0) :
    (d:ℤ) + |∑ j, L.sig j| ≤ b := by
  by_contra! hlt
  have hs : Supported L.total ⊥ A := by
    apply h.support hp hd
    intro V _ T ht y hy
    change weight L.total y = 0
    by_contra hy'
    have hlen := L.length hdim (ht.2 y hy) hy'
    have hb := ht.1
    omega
  exact hn (hs x hx)

theorem standard_weight {a : ℕ} (u : Fin d → I) (z : Fin a → I)
    (hu : ∀ i, L.tag (u i) = some i) (hs : ∀ i, L.coeff (u i) = 1)
    (hz : ∀ i, L.tag (z i) = none) : weight L.total (Sum.elim u z) = d := by
  simp [weight,Fintype.sum_sum_type,total,mark,hu,hs,hz]

theorem determinant_bound [Fintype I] {a : ℕ} (u : Fin d → I) (z : Fin a → I)
    (hu : ∀ i, L.tag (u i) = some i) (hs : ∀ i, L.coeff (u i) = 1)
    (hz : ∀ i, L.tag (z i) = none) {P D : I → I → K}
    (hp : Neutral L.total P) (hd : Neutral L.total D) (hdim : 0 < d)
    {b : ℕ} (h : Generated (L.tested K b) P D (line K u z)) :
    (d:ℤ) + |∑ j, L.sig j| ≤ b := by
  have hi : Injective u := by
    intro i j e
    have hh := congrArg L.tag e
    rwa [hu,hu,Option.some.injEq] at hh
  apply L.unbalanced hp hd hdim h (show line K u z (Sum.elim u z) ≠ 0 by
    rw [line_value K u z hi]; exact one_ne_zero)
  rw [L.standard_weight u z hu hs hz]
  omega

end Labels
end Nilsson.FourSharp

#print axioms Nilsson.FourSharp.line_value
#print axioms Nilsson.FourSharp.Labels.unbalanced
#print axioms Nilsson.FourSharp.Labels.determinant_bound
