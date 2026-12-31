module

public import Nilsson.FiniteCycleExterior

/-! # The joint invariants of an exterior sector and a coefficient action -/

@[expose] public section
noncomputable section
namespace Nilsson.FiniteCycle.Exterior

open Module

variable {K E Γ J L Q : Type*} [Field K] [AddCommGroup E] [Module K E]
    [AddCommGroup Q] [Module K Q] [Monoid Γ]

variable (B : Form K E) (ρ : Γ →* End K Q)

def coeff : Submodule K Q where
  carrier := {q | ∀ t, ρ t q = q}
  zero_mem' := fun t => map_zero _
  add_mem' := fun {x y} hx hy t => by rw [map_add,hx t,hy t]
  smul_mem' := fun c x hx t => by rw [map_smul,hx t]

def jointOne (J : Type*) : Submodule K (E [⋀^J]→ₗ[K] Q) where
  carrier := {f | ∀ g, Preserves B g → ∀ t (x : J → E), ρ t (f (g ∘ x)) = f x}
  zero_mem' := fun _ _ _ _ => map_zero _
  add_mem' := by
    intro f h hf hh g hg t x
    simp only [add_apply,map_add,hf g hg,hh g hg]
  smul_mem' := by
    intro c f hf g hg t x
    simp only [smul_apply,map_smul,hf g hg]

def jointTwo (J L : Type*) : Submodule K (E [⋀^J]→ₗ[K] (E [⋀^L]→ₗ[K] Q)) where
  carrier := {f | ∀ g, Preserves B g → ∀ t (x : J → E) (y : L → E),
    ρ t (f (g ∘ x) (g ∘ y)) = f x y}
  zero_mem' := fun _ _ _ _ _ => map_zero _
  add_mem' := by
    intro f h hf hh g hg t x y
    simp only [add_apply,map_add,hf g hg,hh g hg]
  smul_mem' := by
    intro c f hf g hg t x y
    simp only [smul_apply,map_smul,hf g hg]

def jointOneEquiv (J : Type*) : jointOne B ρ J ≃ₗ[K] one B (coeff ρ) J where
  toFun f := ⟨f.val.codRestrict (coeff ρ)
    (fun x t => f.property 1 (fun _ _ => rfl) t x),by
      intro g hg x
      apply Subtype.ext
      have hh := f.property g hg 1 x
      rw [map_one] at hh
      exact hh⟩
  invFun f := ⟨(coeff ρ).subtype.compAlternatingMap f.val,by
    intro g hg t x
    change ρ t (f.val (g ∘ x)).val = (f.val x).val
    rw [f.property g hg x]
    exact (f.val x).property t⟩
  left_inv f := rfl
  right_inv f := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def jointRestrict (f : jointTwo B ρ J L) :
    E [⋀^J]→ₗ[K] (E [⋀^L]→ₗ[K] (coeff ρ)) where
  toFun x := (f.val x).codRestrict (coeff ρ)
    (fun y t => f.property 1 (fun _ _ => rfl) t x y)
  map_update_add' x i a b := by
    apply AlternatingMap.ext
    intro y
    apply Subtype.ext
    exact congrArg (fun w : E [⋀^L]→ₗ[K] Q => w y) (f.val.map_update_add x i a b)
  map_update_smul' x i c a := by
    apply AlternatingMap.ext
    intro y
    apply Subtype.ext
    exact congrArg (fun w : E [⋀^L]→ₗ[K] Q => w y) (f.val.map_update_smul x i c a)
  map_eq_zero_of_eq' x i j h hij := by
    apply AlternatingMap.ext
    intro y
    apply Subtype.ext
    exact congrArg (fun w : E [⋀^L]→ₗ[K] Q => w y) (f.val.map_eq_zero_of_eq x h hij)

def jointTwoEquiv (J L : Type*) : jointTwo B ρ J L ≃ₗ[K] two B (coeff ρ) J L where
  toFun f := ⟨jointRestrict B ρ f,by
    intro g hg x y
    apply Subtype.ext
    have hh := f.property g hg 1 x y
    rw [map_one] at hh
    exact hh⟩
  invFun f := ⟨(LinearMap.compAlternatingMapₗ (S:=K) (coeff ρ).subtype).compAlternatingMap f.val,by
    intro g hg t x y
    change ρ t (f.val (g ∘ x) (g ∘ y)).val = (f.val x y).val
    rw [f.property g hg x y]
    exact (f.val x y).property t⟩
  left_inv f := rfl
  right_inv f := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end Nilsson.FiniteCycle.Exterior

#print axioms Nilsson.FiniteCycle.Exterior.jointOneEquiv
#print axioms Nilsson.FiniteCycle.Exterior.jointTwoEquiv
