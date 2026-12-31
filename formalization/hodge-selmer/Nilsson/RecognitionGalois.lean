module

public import Nilsson.RecognitionConjugation
public import Nilsson.RecognitionPower

/-! Simultaneous fixed spaces of a conjugate family descend in every
tensor power, even for an infinite family of matrices. -/
@[expose] public section
noncomputable section
namespace Nilsson.Recognition
open Module

variable {k K I : Type*} [Field k] [Field K] [Algebra k K] [Fintype I]

open scoped Classical
open Matrix

variable (S : Set (Matrix I I K))

def Conjugates (k : Type*) [Field k] [Algebra k K] : Prop :=
  ∀ σ : K ≃ₐ[k] K, ∀ g ∈ S, g.map σ ∈ S

def fixed (n : ℕ) : Submodule K (Tensor K I n) where
  carrier := {x | ∀ g ∈ S, power g n *ᵥ x = x}
  zero_mem' := fun g _ => mulVec_zero _
  add_mem' := by
    intro x y hx hy g hg
    rw [mulVec_add,hx g hg,hy g hg]
  smul_mem' := by
    intro c x hx g hg
    rw [mulVec_smul,hx g hg]

theorem fixed_stable (n : ℕ) (h : Conjugates S k) :
    ConjugateStable (fixed S n) k := by
  intro σ x hx g hg
  have he := hx _ (h σ.symm g hg)
  let f := σ.toAlgHom.toRingHom
  have e : (g.map σ.symm).map f = g := by
    ext i j
    exact σ.apply_symm_apply _
  have em : (power (g.map σ.symm) n).map f = power g n := by
    rw [← power_map,e]
  ext i
  have hi := congrArg f (congrFun he i)
  rw [RingHom.map_mulVec,em] at hi
  exact hi

theorem fixed_descent (n : ℕ) (hf : FixedField k K) (h : Conjugates S k) :
    fixed S n = Submodule.span K (base K '' {y : Tensor k I n | base K y ∈ fixed S n}) := by
  apply le_antisymm
  · intro x hx
    exact scalar_descent _ hf (fixed_stable S n h) _ hx
  · apply Submodule.span_le.mpr
    rintro z ⟨x,hx,rfl⟩
    exact hx

end Nilsson.Recognition

