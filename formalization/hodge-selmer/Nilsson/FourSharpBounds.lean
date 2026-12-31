module

public import Nilsson.FourSharpIndividual

/-!
# Upper estimates for every profile in fixed dimension

Small ideals and orthogonal ideals have cost at most g. A larger
linear ideal has one standard and one dual copy and admits the
displayed signature. At full size either the signature is balanced
or the reciprocal torus fixes the targets. In bounded powers a moved
coordinate supplies the exterior monomial required below.
-/

@[expose] public section
noncomputable section
namespace Nilsson.FourSharp

open Finset
open scoped Classical

inductive Signature (g n : ℕ) : Prop
  | short (h : n ≤ g)
  | unitary (p q : ℕ) (hq : 2 ≤ q) (hp : q ≤ p) (dim : p+q ≤ g)
      (length : n = 2*p) (full : p+q = g → p = q)

inductive ExteriorSignature (g m n : ℕ) : Prop
  | short (h : n ≤ g)
  | unitary (p q : ℕ) (hq : 2 ≤ q) (hp : q ≤ p) (dim : p+q ≤ g)
      (length : n = 2*p)
      (I U : Type) [Fintype I] [Fintype U] (A : Labels I (p+q))
      (sig : |∑ j, A.sig j| = (p:ℤ)-q)
      (count : ∀ z : ℤ, |z| = 1 → #{i | A.trivial i = z} ≤ m*(g-(p+q)))
      (x : U → I) (hx : Function.Injective x) (h : A.Invariant x)
      (hn : weight A.total x ≠ 0)

theorem Signature.bound {g n : ℕ} (hg : 4 ≤ g) (even : Even n) (h : Signature g n) :
    n ≤ maximum g := by
  obtain ⟨k,hk⟩ := even
  unfold maximum
  cases h with
  | short h => omega
  | unitary p q hq hp dim length full =>
    by_cases he : p+q = g
    · have h := full he
      omega
    omega

theorem ExteriorSignature.bound {g m n : ℕ} (hg : 4 ≤ g) (hm : 1 ≤ m)
    (even : Even n) (h : ExteriorSignature g m n) : n ≤ 2*cutoff g m := by
  cases h with
  | short h =>
    obtain ⟨k,hk⟩ := even
    have hh := cutoff_bounds hg hm
    omega
  | unitary p q hq hp dim length I U A sig count x hx h hn =>
    have hh := A.finite_cost hg hq hp hm rfl dim sig count hx h hn
    omega

namespace Profile

variable {L T I : Type*} [Group L] [MulAction L T] [Fintype I] (P : Profile L T I)

theorem upper {b : ℕ} (hb : 4 ≤ b) (he : Even b)
    (tests : ∀ i, ¬ Fixes (P.test i) P.target → P.cost i ≤ b) : P.answer ≤ b :=
  P.individual.2 ⟨by omega,he,P.sufficient hb he tests⟩

theorem sharp_upper {g : ℕ} (hg : 4 ≤ g)
    (tests : ∀ i, ¬ Fixes (P.test i) P.target → Signature g (P.cost i)) :
    P.answer ≤ maximum g := by
  apply P.upper (le_max_left _ _)
  · exact ⟨max 2 (g-3),by omega⟩
  exact fun i hi => (tests i hi).bound hg (P.even i)

theorem finite_upper {g m j : ℕ} (hg : 4 ≤ g) (hm : 1 ≤ m)
    (hj : 2 ≤ j) (ht : j ≤ m*g-2)
    (self : P.enough (2*j)) (dual : m*g-j < j → P.enough (2*(m*g-j)))
    (tests : ∀ i, ¬ Fixes (P.test i) P.target → ExteriorSignature g m (P.cost i)) :
    P.answer ≤ 2*half g m j := by
  have hc := cutoff_bounds hg hm
  have hw : P.answer ≤ 2*cutoff g m :=
    P.upper (by omega) ⟨_,two_mul _⟩ fun i hi => (tests i hi).bound hg hm (P.even i)
  have he : P.answer ≤ 2*j := P.individual.2 ⟨by omega,⟨j,two_mul _⟩,self⟩
  unfold half
  by_cases hd : m*g-j < j
  · have hh : P.answer ≤ 2*(m*g-j) :=
      P.individual.2 ⟨by omega,⟨_,two_mul _⟩,dual hd⟩
    omega
  omega

end Profile
end Nilsson.FourSharp

#print axioms Nilsson.FourSharp.Signature.bound
#print axioms Nilsson.FourSharp.ExteriorSignature.bound
#print axioms Nilsson.FourSharp.Profile.sharp_upper
#print axioms Nilsson.FourSharp.Profile.finite_upper
