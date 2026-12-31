module

public import Nilsson.FiniteCycleExterior

/-! # Alternating the product of the pairings -/

@[expose] public section
noncomputable section
namespace Nilsson.FiniteCycle.Exterior

open Finset Module Function
open scoped Classical

variable {K E J : Type*} [Field K] [AddCommGroup E] [Module K E]
    [Fintype J] [DecidableEq J]

variable (B : Form K E)

def raw (x : J × Bool → E) : K := ∏ j, B (x (j,false)) (x (j,true))

def rest (x : J × Bool → E) (i : J) : K :=
  ∏ j ∈ univ.erase i, B (x (j,false)) (x (j,true))

theorem split_pair [DecidableEq (J × Bool)] (x : J × Bool → E) (i : J) (b : Bool) (z : E) :
    raw B (update x (i,b) z) = rest B x i *
      if b then B (x (i,false)) z else B z (x (i,true)) := by
  unfold raw rest
  rw [← prod_erase_mul _ _ (mem_univ i)]
  congr 1
  · apply prod_congr rfl
    intro j hj
    have hn := (mem_erase.mp hj).1
    simp [hn]
  cases b <;> simp

def rawMap (J : Type*) [Fintype J] [DecidableEq J] : (J × Bool → E) →ₘₗ[K] K where
  toFun := raw B
  map_update_add' x p a b := by
    obtain ⟨i,d⟩ := p
    rw [split_pair,split_pair,split_pair]
    cases d <;> simp [map_add,mul_add]
  map_update_smul' x p c a := by
    obtain ⟨i,d⟩ := p
    rw [split_pair,split_pair]
    cases d <;> simp [map_smul,mul_left_comm]

def alt (J : Type*) [Fintype J] [DecidableEq J] : E [⋀^(J × Bool)]→ₗ[K] K :=
  (rawMap B J).alternatization

theorem alt_eval (x : J × Bool → E) :
    alt B J x = ∑ σ : Equiv.Perm (J × Bool), σ.sign • raw B (x ∘ σ) :=
  MultilinearMap.alternatization_apply _ _

theorem alt_invariant (J : Type*) [Fintype J] [DecidableEq J] :
    alt B J ∈ one B K (J × Bool) := by
  intro g hg x
  simp only [alt_eval,raw,Function.comp_apply,hg _ _]

end Nilsson.FiniteCycle.Exterior

#print axioms Nilsson.FiniteCycle.Exterior.alt_invariant
