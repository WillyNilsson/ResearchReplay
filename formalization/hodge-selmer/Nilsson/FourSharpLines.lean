module

public import Nilsson.FourSharpLower

/-!
# Projection and contraction of determinant lines

The volume tensor uses the unnormalized signed sum in a joint
basis. A perfect pairing identifies one chosen frame with the dual
frame in the opposite block.
-/

@[expose] public section
noncomputable section
namespace Nilsson.FourSharp.Lines

open Function Finset Equiv
open scoped Classical

variable {K V : Type*} [Field K] {J L : Type} [Fintype J] [Fintype L] [DecidableEq J] [DecidableEq L]

def volume (K : Type*) [Field K] (u : J → V) : Tensor K V J :=
  fun x => ∑ σ : Perm J, if x = u ∘ σ then ((σ.sign : ℤ) : K) else 0

theorem eval (K : Type*) [Field K] {u : J → V} (hu : Injective u) (σ : Perm J) :
    volume K u (u ∘ σ) = ((σ.sign : ℤ) : K) := by
  unfold volume
  rw [sum_eq_single_of_mem σ (mem_univ _)]
  · exact ite_eq_left rfl
  intro τ _ hn
  apply ite_eq_right
  intro h
  apply hn
  exact Equiv.ext fun j => hu (congrFun h j).symm

theorem support {u x : J → V} (h : volume K u x ≠ 0) : ∃ σ : Perm J, x = u ∘ σ := by
  obtain ⟨σ,_,hs⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨σ,by by_contra hn; exact hs (ite_eq_right hn)⟩

theorem describes {u x : J → V} (hu : Injective u) :
    volume K u x ≠ 0 ↔ Injective x ∧ ∀ j, x j ∈ Set.range u := by
  constructor
  · intro h
    obtain ⟨σ,rfl⟩ := support h
    exact ⟨hu.comp σ.injective,fun i => ⟨σ i,rfl⟩⟩
  rintro ⟨hx,hr⟩
  choose f hf using hr
  have hi : Injective f := by
    intro i j h
    apply hx
    rw [← hf,← hf,h]
  let σ : Perm J := Equiv.ofBijective f ⟨hi,Finite.injective_iff_surjective.mp hi⟩
  have he : x = u ∘ σ := (funext hf).symm
  rw [he,eval K hu]
  have hw : ((σ.sign:ℤ):K) * ((σ.sign:ℤ):K) = 1 := by
    rw [← Int.cast_mul,← Units.val_mul,Int.units_mul_self,Units.val_one,Int.cast_one]
  exact left_ne_zero_of_mul_eq_one hw

/-- Sum of contractions of corresponding slots, in bases paired
by a permutation f. Only the values of f on the first frame matter. -/
theorem contraction (K : Type*) [Field K] [Fintype V] {u v : J → V}
    (hv : Injective v) (f : V → V) (hf : ∀ i, f (u i) = v i) :
    (∑ x : J → V, volume K u x * volume K v (f ∘ x)) = (Fintype.card J).factorial := by
  unfold volume
  simp_rw [sum_mul]
  rw [sum_comm]
  have he (σ : Perm J) :
      (∑ x : J → V, (if x = u ∘ σ then ((σ.sign:ℤ):K) else 0) *
        volume K v (f ∘ x)) = 1 := by
    rw [sum_eq_single_of_mem (u ∘ σ) (mem_univ _)]
    · have hσ : f ∘ (u ∘ σ) = v ∘ σ := by funext j; exact hf _
      rw [ite_eq_left rfl,hσ,eval K hv,← Int.cast_mul,← Units.val_mul,
        Int.units_mul_self,Units.val_one,Int.cast_one]
    intro x _ h
    rw [ite_eq_right h,zero_mul]
  change (∑ σ : Perm J, ∑ x : J → V, (if x = u ∘ σ then ((σ.sign:ℤ):K) else 0) *
    volume K v (f ∘ x)) = _
  simp only [he,sum_const,card_univ,nsmul_eq_mul,mul_one,Fintype.card_perm]

end Nilsson.FourSharp.Lines

#print axioms Nilsson.FourSharp.Lines.describes
#print axioms Nilsson.FourSharp.Lines.contraction
