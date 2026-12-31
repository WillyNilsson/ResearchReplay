module

public import Nilsson.FourSharpBounds

/-!
# Sharp and finite maxima across target families

The hypotheses expose the two geometric inputs separately. A uniform
upper argument gives a profile and signature data on every object.
For the lower argument a suitable signature admits an example, and
any proposed generation on that example realizes the indicated
tensor expression on a finite joint auxiliary product.
-/

@[expose] public section
noncomputable section
namespace Nilsson.FourSharp

open Finset
open scoped Classical

structure Problem where
  L : Type
  T : Type
  I : Type
  [group : Group L]
  [action : MulAction L T]
  [indices : Fintype I]
  profile : Profile L T I

attribute [local instance] Problem.group Problem.action Problem.indices

def Problem.length (P : Problem) := P.profile.answer

def Problem.uniform (P : Problem) (g : ℕ) :=
  ∀ i, ¬ Fixes (P.profile.test i) P.profile.target → Signature g (P.profile.cost i)

def Problem.bounded (P : Problem) (g m j : ℕ) :=
  P.profile.enough (2*j) ∧ (m*g-j < j → P.profile.enough (2*(m*g-j))) ∧
  ∀ i, ¬ Fixes (P.profile.test i) P.profile.target → ExteriorSignature g m (P.profile.cost i)

/-- The unbalanced example of type (p,2). U carries the initial
alternating tensor, V the polarization slots. The zero power uses
an empty second slot set. -/
inductive Persists (p b : ℕ) : Prop
  | product (I U V K : Type) [Fintype I] [Fintype U] [Fintype V] [Field K]
      (L : Labels I (p+2)) (sig : ∑ i, L.sig i = (p:ℤ)-2)
      (P D : I → I → K) (hp : Neutral L.total P) (hd : Neutral L.total D)
      (A : Tensor K I U) (skew : Skew A)
      (x : U → I) (hx : A x ≠ 0) (hn : weight L.total x ≠ 0)
      (B : Tensor K I V) (hb : Supported L.total ⊥ B)
      (c : Equiv.Perm (U ⊕ V) → K)
      (hl : Set.InjOn (cup c B) {A | Skew A})
      (expr : Generated (L.tested K b) P D (cup c B A)) : Persists p b

theorem Persists.lower {p b : ℕ} (hp : 2 ≤ p) (h : Persists p b) : 2*p ≤ b := by
  cases h with
  | product I U V K L sig P D hp' hd A skew x hx hn B hb c hl expr =>
    have he := L.polarized hp' hd (by omega) hb hl skew hx hn expr
    rw [sig,abs_of_nonneg (by omega)] at he
    omega

def Example (S : Set Problem) (p : ℕ) :=
  ∃ P ∈ S, ∀ b, P.profile.enough b → Persists p b

theorem attain {S : Set Problem} {p : ℕ}
    (upper : ∀ P ∈ S, P.length ≤ 2*p)
    (hp : 2 ≤ p) (ex : Example S p) : IsGreatest (Problem.length '' S) (2*p) := by
  obtain ⟨P,hP,h⟩ := ex
  have he : 2*p ≤ P.length := (h P.length P.profile.individual.1.2.2).lower hp
  refine ⟨⟨P,hP,le_antisymm (upper P hP) he⟩,?_⟩
  rintro _ ⟨Q,hQ,rfl⟩
  exact upper Q hQ

theorem sharp {g : ℕ} (hg : 4 ≤ g) (S : Set Problem)
    (upper : ∀ P ∈ S, P.uniform g)
    (examples : ∀ p : ℕ, 2 ≤ p → p+2 ≤ g → (2 < p → p+3 ≤ g) → Example S p) :
    IsGreatest (Problem.length '' S) (maximum g) := by
  let p := max 2 (g-3)
  have he : maximum g = 2*p := by unfold maximum p; omega
  rw [he]
  refine attain ?_ (le_max_left _ _) (examples p (le_max_left _ _) ?_ ?_)
  · intro P hP
    rw [← he]
    exact P.profile.sharp_upper hg (upper P hP)
  · unfold p
    omega
  · unfold p
    omega

theorem finite {g m j : ℕ} (hg : 4 ≤ g) (hm : 1 ≤ m)
    (hj : 2 ≤ j) (ht : j ≤ m*g-2) (S : Set Problem)
    (upper : ∀ P ∈ S, P.bounded g m j)
    (examples : ∀ p : ℕ, 2 ≤ p → p+2 ≤ g → p-2 ≤ m*(g-(p+2)) →
      p ≤ j → j+p ≤ m*g → Example S p) :
    IsGreatest (Problem.length '' S) (2*half g m j) := by
  obtain ⟨ha,hb,hc,hd,he⟩ := finite_target hg hm hj ht
  apply attain _ ha (examples _ ha hb hc hd he)
  intro P hP
  obtain ⟨h,h',t⟩ := upper P hP
  exact P.profile.finite_upper hg hm hj ht h h' t

end Nilsson.FourSharp

#print axioms Nilsson.FourSharp.Persists.lower
#print axioms Nilsson.FourSharp.sharp
#print axioms Nilsson.FourSharp.finite
