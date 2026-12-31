module

public import Nilsson.FourSharpPolarization
public import Mathlib.LinearAlgebra.Determinant

/-!
# Lifting the determinant-one action to a joint product

Inflation can add new types, represented here by empty multiplicity
in the old space. On every old irreducible use the same operator,
on every new one the identity. New pairings must either be between
new types or respect a pairing already present.
-/

@[expose] public section
noncomputable section
namespace Nilsson.FourSharp.Centralizer

open Module
open scoped Classical

variable {K I : Type*} [Field K]
    {J N : I → Type*} {U : I → Type*}
    [∀ i, AddCommGroup (U i)] [∀ i, Module K (U i)]

def diagonal (J : I → Type*) (g : ∀ i, U i ≃ₗ[K] U i) :
    Space J U ≃ₗ[K] Space J U where
  toFun x p := g p.1 (x p)
  invFun x p := (g p.1).symm (x p)
  left_inv x := by funext p; exact (g _).symm_apply_apply _
  right_inv x := by funext p; exact (g _).apply_symm_apply _
  map_add' x y := by funext p; exact map_add (g _) _ _
  map_smul' c x := by funext p; exact map_smul (g _) _ _

def restrict (ι : ∀ i, J i ↪ N i) (x : Space N U) : Space J U :=
  fun p => x ⟨p.1,ι _ p.2⟩

namespace Comm

variable {f : Space J U ≃ₗ[K] Space J U} (h : Comm f)

def extend (i : I) : U i ≃ₗ[K] U i :=
  if hi : Nonempty (J i) then h.unit i (Classical.choice hi) else LinearEquiv.refl K _

theorem extended : Acts f h.extend := by
  rintro x ⟨i,a⟩
  rw [extend,dite_eq_left (show Nonempty (J i) from ⟨a⟩)]
  exact h.apply i _ a x

end Comm

namespace Pairing

variable (A : Pairing K J U) (B : Pairing K N U)

def Compatible : Prop :=
  ∀ i j, (∃ (a : N i) (b : N j), B.m ⟨i,a⟩ ⟨j,b⟩ ≠ 0) →
    (¬ Nonempty (J i) ∧ ¬ Nonempty (J j)) ∨
    ((∃ (a : J i) (b : J j), A.m ⟨i,a⟩ ⟨j,b⟩ ≠ 0) ∧ B.β i j = A.β i j)

variable {A B}

theorem extend_preserves (c : A.Compatible B) {f : Space J U ≃ₗ[K] Space J U}
    (h : Comm f) (hf : A.isometry f) : B.preserves h.extend := by
  intro i j hh x y
  rcases c i j hh with ⟨hi,hj⟩|⟨he,hβ⟩
  · rw [Comm.extend,Comm.extend,dite_eq_right hi,dite_eq_right hj]
    rfl
  rw [hβ]
  exact A.necessary h.extended hf _ _ he x y

theorem lift [Fintype I] [∀ i, Fintype (N i)] (c : A.Compatible B)
    (ι : ∀ i, J i ↪ N i) {f : Space J U ≃ₗ[K] Space J U}
    (h : Comm f) (hf : A.isometry f)
    (hd : ∀ i (a : J i), LinearMap.det (block f i a) = 1) :
    ∃ F : Space N U ≃ₗ[K] Space N U, Comm F ∧ B.isometry F ∧
      (∀ i (a : N i), LinearMap.det (block F i a) = 1) ∧
      ∀ x, restrict ι (F x) = f (restrict ι x) := by
  let F := diagonal N h.extend
  have hh : Acts F h.extend := fun _ _ => rfl
  refine ⟨F,hh.comm,B.sufficient hh (extend_preserves c h hf),?_,?_⟩
  · intro i a
    have he : block F i a = (h.extend i).toLinearMap := by
      apply LinearMap.ext
      intro x
      change h.extend i (put ⟨i,a⟩ x ⟨i,a⟩) = _
      rw [get]
      rfl
    rw [he,Comm.extend]
    split
    next hi => exact hd i (Classical.choice hi)
    exact LinearMap.det_id
  intro x
  funext p
  exact (h.extended (restrict ι x) p).symm

end Pairing
end Nilsson.FourSharp.Centralizer

#print axioms Nilsson.FourSharp.Centralizer.Pairing.extend_preserves
#print axioms Nilsson.FourSharp.Centralizer.Pairing.lift
