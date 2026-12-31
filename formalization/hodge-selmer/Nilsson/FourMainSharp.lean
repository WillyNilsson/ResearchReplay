module

public import Nilsson.FourMainLocal
public import Nilsson.FourSharpIndividual

/-!
# Stabilizer normalization for an individual tensor profile

This is the input needed for Profile.adjust in the sharp upper
bound. Every cutoff may use a different finite joint product and
a different tensor stabilizer.
-/

@[expose] public section
noncomputable section
namespace Nilsson.FourMain

open FourSharp

variable {L T I : Type*} [Group L] [MulAction L T]

/-- At each cutoff choose an actual finite product presentation.
The allowed adjustment subgroup N restricts into the Hodge group
together with the omitted tests. A presented stabilizer element is
only required to be in the image of the joint group G. -/
inductive Presented (U : Subgroup L) (S : Set L) : Prop
  | mk (G K J R : Type) [Group G] [Field K] [IsAlgClosed K]
      [Fintype R] [Fintype J] [Nonempty J] (C : CM G K J) (N : Subgroup G)
      (V : Column.{0,0,0} G K) (A : R → Ideal.{0,0,0,0} V)
      (B : R → Set (Column.{0,0,0} G K)) (q : G →* L)
      (includeH : C.H ≤ N) (hq : ∀ h ∈ N, q h ∈ U)
      (diagram : ∀ i, Ideal.Diagram C (A i) (localAd C N A i))
      (center : ∀ i, Ideal.Center C (A i) (localLift C N B i) (B i))
      (original : Set (Column.{0,0,0} G K))
      (built : ∀ X ∈ original, Column.Build C (⋃ i, B i) X)
      (detect : ∀ g, (∀ X ∈ original, X.Fix g) → q g = 1)
      (cover : ∀ x ∈ S, ∃ g, q g = x)

theorem Presented.adjust {U : Subgroup L} {S : Set L} (p : Presented U S) : S ⊆ U := by
  cases p with
  | mk G K J R C N V A B q incl hq diag center orig build det cover =>
    intro x hx
    obtain ⟨g,rfl⟩ := cover x hx
    exact (Reduction.of_local incl diag center).restrict q U hq orig build det g

/-- Produce the profile of Theorem individual with the global
stabilizer adjustment proved from the local data. -/
def profile (H : Subgroup L) (target : Set T) (hodge : Fixes (H:Set L) target)
    (cost : I → ℕ) (even : ∀ i, Even (cost i)) (test : I → Set L)
    (generated : ℕ → T → Prop)
    (pairs : (∀ x ∈ target, generated 2 x) ↔ Fixes (Set.univ : Set L) target)
    (joint : ∀ i g, g ∈ test i → ∀ x ∈ target, ∀ b,
      generated b x → Realized (cost i) b g x)
    (stab : ℕ → Set L)
    (recognize : ∀ b, 4 ≤ b → Even b → ∀ x ∈ target,
      (∀ g ∈ stab b, g • x = x) → generated b x)
    (localData : ∀ b, 4 ≤ b → Even b →
      Presented (Subgroup.closure ((H:Set L) ∪ {g | ∃ i, b < cost i ∧ g ∈ test i})) (stab b)) :
    Profile L T I where
  H := H
  target := target
  hodge := hodge
  cost := cost
  even := even
  test := test
  generated := generated
  pairs := pairs
  joint := joint
  stab := stab
  recognize := recognize
  adjust b hb he := (localData b hb he).adjust

end Nilsson.FourMain

#print axioms Nilsson.FourMain.Presented.adjust
#print axioms Nilsson.FourMain.profile
