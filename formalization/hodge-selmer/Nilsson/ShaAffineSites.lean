module

public import Nilsson.ShaAffineLocal
import Mathlib.Algebra.BigOperators.Pi

/-! The two nontrivial local cases in eq:ctbits. We state separately
the inflation and local invariant inputs used in the arithmetic proof. -/

@[expose] public section
noncomputable section
namespace Nilsson.ShaBase.Local
open Finset
open scoped Classical
attribute [local instance] Local.gg Local.ge Local.me Local.fe
variable {P C : Type*} [Fintype P] [AddCommGroup C] {ι : F →+ C}
  (L : Local P ι)

def normalCup (u : P → F) (a b : L.E) :=
  L.A.localCup (L.A.replace L.y b) (L.A.translateLift (L.z u) (L.χ u) a)
    (L.A.adjust (L.A.replace L.x a) (Action.origin L.y L.γ L.M a) b) (L.χ u)

theorem normal_closed (u : P → F) (a b : L.E) : Closed (L.normalCup u a b) := by
  exact L.A.closed _ _ _ _ _ (L.A.cocycle_replace L.y L.hy b)
    (L.A.gamma_adjust _ _ _ (L.A.cocycle_replace L.x L.hx a)
      (L.A.gamma_origin L.x L.y L.γ L.hy L.hγ a) b) (L.hχ u)
    (L.A.lift_replace L.x (L.z u) (L.χ u) (L.hz u) (L.hχ u) a)

/-- Factorization of the normalized cochain through a finite quotient
and vanishing of the invariant on inflated closed cochains. -/
def Unramified := ∀ u, ∃ (a b : L.E) (Q : Type) (_ : Group Q) (_ : Finite Q)
    (π : L.Γ →* Q) (_ : Function.Surjective π) (f : Q → Q → F),
    (∀ g h, L.normalCup u a b g h = f (π g) (π h)) ∧
    ∀ k : Q → Q → F, Closed k → L.inv (embed ι (fun g h => k (π g) (π h))) = 0

theorem unramified_zero (h : L.Unramified) (u : P → F) : L.difference u = 0 := by
  obtain ⟨a,b,Q,gq,fq,π,hπ,f,hf,vanish⟩ := h u
  have hc : Closed f := by
    intro x y z
    obtain ⟨g,rfl⟩ := hπ x
    obtain ⟨r,rfl⟩ := hπ y
    obtain ⟨s,rfl⟩ := hπ z
    have hh := L.normal_closed u a b g r s
    simp only [hf,map_mul] at hh
    exact hh
  rw [L.normalized u a b]
  change L.inv (embed ι (L.normalCup u a b)) = 0
  rw [show L.normalCup u a b = _ from funext (fun g => funext (hf g))]
  exact vanish f hc

def rootValue (a : L.E) (g : L.Γ) := L.M.affine (L.γ g) (L.y g) a

def symbol (a : L.E) (ψ : L.Γ → F) :=
  L.inv (embed ι (fun g h => ψ g * L.rootValue a h))

theorem root_symbol (a b : L.E) (ha : L.A.replace L.x a = 0) (hb : L.A.replace L.y b = 0)
    (u : P → F) : L.difference u = L.symbol a (L.χ u) := by
  rw [L.class_invariant u (L.A.correction (L.A.translateLift (L.z u) (L.χ u) a) b),
    L.A.at_root _ _ _ _ _ _ _ ha hb (L.hz u) (L.hχ u)]
  rfl

/-- At the chosen place p, the local basis characters are ψ q.
The mixed unramified symbols vanish, and the remaining symbol reads
the bit of the affine-root character. -/
def Selected (p : P) (bit : F) :=
  ∃ (a b : L.E) (ψ : P → L.Γ → F),
    L.A.replace L.x a = 0 ∧ L.A.replace L.y b = 0 ∧
    (∀ u g, L.χ u g = ∑ q, u q * ψ q g) ∧
    (∀ q, q ≠ p → L.symbol a (ψ q) = 0) ∧
    L.symbol a (ψ p) = ι bit

theorem selected_bit (p : P) (bit : F) (h : L.Selected p bit) (u : P → F) :
    L.difference u = ι (u p * bit) := by
  obtain ⟨a,b,ψ,ha,hb,hχ,hoff,hon⟩ := h
  rw [L.root_symbol a b ha hb]
  let term (q : P) := embed ι (fun g k => (u q * ψ q g) * L.rootValue a k)
  have he : embed ι (fun g k => L.χ u g * L.rootValue a k) = ∑ q, term q := by
    ext g k
    simp only [term,embed,hχ,sum_mul,map_sum,Finset.sum_apply]
  unfold symbol
  rw [he,map_sum,sum_eq_single p]
  · rcases (show ∀ x : F, x = 0 ∨ x = 1 by decide) (u p) with hu|hu
    · have h0 : term p = 0 := by ext g k; simp [term,embed,hu]
      rw [h0,map_zero,hu,zero_mul,map_zero]
    simp only [term,hu,one_mul]
    exact hon
  · intro q _ hq
    rcases (show ∀ x : F, x = 0 ∨ x = 1 by decide) (u q) with hu|hu
    · have h0 : term q = 0 := by ext g k; simp [term,embed,hu]
      rw [h0,map_zero]
    simp only [term,hu,one_mul]
    exact hoff q hq
  simp

end Nilsson.ShaBase.Local
end
