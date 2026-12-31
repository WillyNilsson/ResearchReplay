module

public import Nilsson.ShaAffineCyclic
import Mathlib.Tactic.Ring

/-! The mixed unramified symbols vanish on a cyclic quotient lifted
to degree four. This leaves just the diagonal Hilbert symbol. -/

@[expose] public section
noncomputable section
namespace Nilsson.ShaBase.Local
open Finset
open scoped Classical
attribute [local instance] Local.gg Local.ge Local.me Local.fe
variable {P C : Type*} [Fintype P] [AddCommGroup C] {ι : F →+ C}
  (L : Local P ι)

def Frobenius (I : Set L.Γ) (σ : L.Γ) :=
  ∃ d : L.Γ → ℕ, (∀ g h, d (g*h) ≡ d g + d h [MOD 4]) ∧
    ∀ v, L.unramifiedChar I v → ∀ g, v g = v (σ^(d g))

theorem cross_zero (I : Set L.Γ) (σ : L.Γ) (fr : L.Frobenius I σ)
    (t v : L.Γ → F) (ht : L.unramifiedChar I t) (hv : L.unramifiedChar I v) :
    L.localInvariant t v = 0 := by
  let k := fun g h => t g * v h
  have hc : Closed k := by
    intro g h j
    unfold k
    rw [ht.1,hv.1]
    ring
  obtain ⟨d,hd,he⟩ := fr
  have hi : CyclicInflation k := by
    refine ⟨2,by decide,σ,d,hd,fun i => ?_,fun g h => ?_⟩
    · unfold k
      rw [pow_add,pow_two,ht.1,ht.1,ZModModule.add_self,add_zero]
    unfold k
    rw [he t ht g,he v hv h]
  obtain ⟨c,hh⟩ := cyclic_boundary _ hc hi
  change L.inv (embed ι k) = 0
  rw [hh,L.boundary]

def Tested (p : P) (bit : F) :=
  ∃ (I : Set L.Γ) (σ : L.Γ) (ψ : P → L.Γ → F) (a b : L.E),
    L.Frobenius I σ ∧
    (∀ g, L.A.roots L.x g a = a) ∧ (∀ g, L.A.roots L.y g b = b) ∧
    (∀ g ∈ I, L.rootValue a g = 0) ∧ L.rootValue a σ = bit ∧
    (∀ u g, L.χ u g = ∑ q, u q * ψ q g) ∧
    (∀ q, q ≠ p → L.unramifiedChar I (ψ q)) ∧
    ∀ v, L.unramifiedChar I v → L.localInvariant (ψ p) v = ι (v σ)

theorem tested_selected (p : P) (bit : F) (h : L.Tested p bit) : L.Selected p bit := by
  obtain ⟨I,σ,ψ,a,b,fr,ha,hb,hI,hσ,hχ,hoff,hram⟩ := h
  exact L.selected_of_reciprocity p bit ⟨I,σ,ψ,a,b,ha,hb,hI,hσ,hχ,hoff,
    L.cross_zero I σ fr,hram⟩

def Ordinary := L.Silent ∨ ∀ u, ∃ a b, CyclicInflation (L.normalCup u a b)

theorem ordinary_zero (h : L.Ordinary) (u : P → F) : L.difference u = 0 := by
  rcases h with h|h
  · exact L.silent_zero h u
  obtain ⟨a,b,hc⟩ := h u
  exact L.cyclic_zero u a b hc

end Nilsson.ShaBase.Local
end
