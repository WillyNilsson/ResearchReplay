module

public import Nilsson.ShaAffineNormal
import Mathlib.Tactic.Abel

/-! Local contributions before and after changing a twist. The auxiliary
additive invariant may be any extension from cocycles to cochains with
the specified properties. Its value on noncocycles plays no role in the
conclusions. -/

@[expose] public section
noncomputable section
namespace Nilsson.ShaBase

variable {P C : Type*} [Fintype P] [AddCommGroup C] {ι : F →+ C}

def embed {Γ : Type*} (ι : F →+ C) (k : Γ → Γ → F) : Γ → Γ → C :=
  fun g h => ι (k g h)

structure Local (P : Type*) [Fintype P] (ι : F →+ C) where
  Γ : Type
  E : Type
  [gg : Group Γ]
  [ge : AddCommGroup E]
  [me : Module F E]
  [fe : Fintype E]
  M : Plane E
  A : Action Γ M
  x : Γ → E
  y : Γ → E
  γ : Γ → F
  hx : A.Cocycle x
  hy : A.Cocycle y
  hγ : A.Gamma x y γ
  χ : (P → F) → Γ → F
  hχ : ∀ u, Character (χ u)
  z : (P → F) → Γ → E
  hz : ∀ u, A.LocalLift x (z u) (χ u)
  initial : Γ → E
  correction : Γ → Γ → C
  inv : (Γ → Γ → C) →+ C
  boundary : ∀ c, inv (embed ι (Boundary c)) = 0

attribute [local instance] Local.gg Local.ge Local.me Local.fe

namespace Local
variable (L : Local P ι)

def original (g h : L.Γ) :=
  ι (L.M.e (L.initial g) (L.A.ρ g (L.y h))) - L.correction g h

def twisted (u : P → F) (g h : L.Γ) :=
  ι (L.M.e (L.initial g + L.z u g) (L.A.ρ g (L.y h))) -
    (L.correction g h + ι (L.χ u g * L.γ h))

def difference (u : P → F) := L.inv (L.twisted u) - L.inv L.original

theorem ctlocal (u : P → F) :
    L.difference u = L.inv (embed ι (L.A.localCup L.y (L.z u) L.γ (L.χ u))) := by
  rw [difference,← map_sub]
  apply congrArg L.inv
  ext g h
  simp only [twisted,original,Pi.sub_apply,embed,Action.localCup,map_add,
    LinearMap.add_apply,map_sub]
  abel

theorem class_invariant (u : P → F) (c : L.Γ → F) :
    L.difference u = L.inv (embed ι
      (L.A.localCup L.y (L.z u) L.γ (L.χ u) + Boundary c)) := by
  have he (f g : L.Γ → L.Γ → F) : embed ι (f+g) = embed ι f + embed ι g := by
    ext x y
    exact map_add ι _ _
  rw [L.ctlocal,he,map_add,L.boundary,add_zero]

theorem normalized (u : P → F) (a b : L.E) :
    L.difference u = L.inv (embed ι
      (L.A.localCup (L.A.replace L.y b) (L.A.translateLift (L.z u) (L.χ u) a)
        (L.A.adjust (L.A.replace L.x a) (Action.origin L.y L.γ L.M a) b) (L.χ u))) := by
  rw [L.A.normalized _ _ _ _ _ _ _ (L.hz u) (L.hχ u)]
  exact L.class_invariant u _

def Silent := ∀ u, L.χ u = 0 ∧ L.z u = 0

theorem silent_zero (h : L.Silent) (u : P → F) : L.difference u = 0 := by
  rw [L.ctlocal]
  have he : embed ι (L.A.localCup L.y (L.z u) L.γ (L.χ u)) = 0 := by
    ext g k
    simp [embed,Action.localCup,(h u).1,(h u).2]
  rw [he,map_zero]

end Local
end Nilsson.ShaBase
end
