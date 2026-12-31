module

public import Nilsson.RecognitionDisplacement

/-! A rational pivot in a subspace stable under coefficient
conjugation. Normalizing a vector with minimal support forces all
its coordinates to be fixed. -/
@[expose] public section
noncomputable section
namespace Nilsson.Recognition
open Module

variable {k K I : Type*} [Field k] [Field K] [Algebra k K] [Fintype I]

open scoped Classical

def nz (x : I → K) : Finset I := Finset.univ.filter (fun i => x i ≠ 0)

theorem mem_nz (x : I → K) (i : I) : i ∈ nz x ↔ x i ≠ 0 := by simp [nz]

theorem chosen (x : I → K) (h : x ≠ 0) : ∃ i, i ∈ nz x := by
  by_contra! e
  apply h
  ext i
  by_contra he
  exact e i ((mem_nz x i).mpr he)

def FixedField (k K : Type*) [Field k] [Field K] [Algebra k K] : Prop :=
  ∀ c : K, (∀ σ : K ≃ₐ[k] K, σ c = c) → ∃ a : k, algebraMap k K a = c

variable (U : Submodule K (I → K))

def ConjugateStable (k : Type*) [Field k] [Algebra k K] : Prop :=
  ∀ σ : K ≃ₐ[k] K, ∀ x ∈ U, σ ∘ x ∈ U

theorem minimal (x : I → K) (hx : x ∈ U) (hne : x ≠ 0) :
    ∃ z ∈ U, z ≠ 0 ∧ nz z ⊆ nz x ∧ ∀ w ∈ U, nz w ⊂ nz z → w = 0 := by
  have he : ∃ n : ℕ, ∃ y ∈ U, y ≠ 0 ∧ nz y ⊆ nz x ∧ (nz y).card = n :=
    ⟨_,x,hx,hne,Finset.Subset.refl _,rfl⟩
  obtain ⟨z,hz,hz',hsub,heq⟩ := Nat.find_spec he
  refine ⟨z,hz,hz',hsub,?_⟩
  intro w hw hlt
  by_contra h
  have e := Nat.find_min' he (m:=(nz w).card) ⟨w,hw,h,hlt.1.trans hsub,rfl⟩
  rw [← heq] at e
  exact (Finset.card_lt_card hlt).not_ge e

theorem erase (x z : I → K) (i : I) (hi : i ∈ nz x) (h : z i = 1) (hs : nz z ⊆ nz x) :
    nz (x - (x i) • z) ⊂ nz x := by
  constructor
  · intro j hj
    by_contra he
    have hz : z j = 0 := by_contra fun e => he (hs ((mem_nz z j).mpr e))
    have hx : x j = 0 := by_contra fun e => he ((mem_nz x j).mpr e)
    apply (mem_nz _ _).mp hj
    rw [Pi.sub_apply,Pi.smul_apply,hx,hz,smul_zero,sub_zero]
  · intro he
    apply (mem_nz _ _).mp (he hi)
    rw [Pi.sub_apply,Pi.smul_apply,h,smul_eq_mul,mul_one,sub_self]

end Nilsson.Recognition

