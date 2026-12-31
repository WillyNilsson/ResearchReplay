module

public import Nilsson.ShaAffineGlobal

/-! Local invariant inputs in terms of all unramified characters.
The tested character is proved to be the affine-root character. -/

@[expose] public section
noncomputable section
namespace Nilsson.ShaBase.Local
open Finset
open scoped Classical
attribute [local instance] Local.gg Local.ge Local.me Local.fe
variable {P C : Type*} [Fintype P] [AddCommGroup C] {ι : F →+ C}
  (L : Local P ι)

def unramifiedChar (I : Set L.Γ) (v : L.Γ → F) := Character v ∧ ∀ g ∈ I, v g = 0

def localInvariant (ψ v : L.Γ → F) :=
  L.inv (embed ι (fun g h => ψ g * v h))

/-- The diagonal local condition is the ramified/unramified Hilbert
symbol evaluated on any unramified quadratic character. -/
def Reciprocity (p : P) (bit : F) :=
  ∃ (I : Set L.Γ) (σ : L.Γ) (ψ : P → L.Γ → F) (a b : L.E),
    (∀ g, L.A.roots L.x g a = a) ∧ (∀ g, L.A.roots L.y g b = b) ∧
    (∀ g ∈ I, L.rootValue a g = 0) ∧ L.rootValue a σ = bit ∧
    (∀ u g, L.χ u g = ∑ q, u q * ψ q g) ∧
    (∀ q, q ≠ p → L.unramifiedChar I (ψ q)) ∧
    (∀ t v, L.unramifiedChar I t → L.unramifiedChar I v → L.localInvariant t v = 0) ∧
    (∀ v, L.unramifiedChar I v → L.localInvariant (ψ p) v = ι (v σ))

theorem selected_of_reciprocity (p : P) (bit : F) (h : L.Reciprocity p bit) :
    L.Selected p bit := by
  obtain ⟨I,σ,ψ,a,b,ha,hb,hI,hσ,hχ,hoff,hzero,hram⟩ := h
  have hx := (L.A.fixed_iff L.x a).mp ha
  have hy := (L.A.fixed_iff L.y b).mp hb
  have hu : L.unramifiedChar I (L.rootValue a) :=
    ⟨L.A.root_character L.x L.y L.γ L.hy L.hγ a hx,hI⟩
  exact ⟨a,b,ψ,hx,hy,hχ,fun q hq => hzero _ _ (hoff q hq) hu,
    (hram _ hu).trans (congrArg ι hσ)⟩

end Nilsson.ShaBase.Local
end
