module

public import Nilsson.FourSharpSplit
public import Nilsson.FourSharpReflection
public import Nilsson.FourSharpExact
public import Mathlib.Data.Finset.Max

/-!
# Stabilizer reductions for individual targets

The lower input is a coordinate realization of a proposed expression
on its own finite joint product. The upper input separates the tensor
recognition and normalization steps from the numerical optimization.
-/

@[expose] public section
noncomputable section
namespace Nilsson.FourSharp

open Finset
open scoped Classical

variable {T L : Type*} [Group L] [MulAction L T]

/-- A joint-product realization of an expression of length bound b
and of the test action induced on the original slots. The test can
be either a reciprocal scalar torus or a single reflection. -/
inductive Realized (cut b : ℕ) (g : L) (x : T) : Prop
  | linear (V U K : Type) [Fintype V] [Fintype U] [Field K]
      (d : ℕ) (h : 0 < d) (A : Labels V d) (P D : V → V → K)
      (hp : Neutral A.total P) (hd : Neutral A.total D)
      (length : (cut:ℤ) = d + |∑ j, A.sig j|)
      (view : T → Tensor K V U) (detect : ∀ t, Supported A.total ⊥ (view t) → g • t = t)
      (expr : Generated (A.tested K b) P D (view x)) : Realized cut b g x
  | orthogonal (V U K : Type) [Fintype V] [Fintype U] [Field K]
      (a : V → Option (Fin cut)) (i : Fin cut)
      (P D : V → V → K) (hp : Neutral (Reflection.sign a K i) P)
      (hd : Neutral (Reflection.sign a K i) D)
      (view : T → Tensor K V U)
      (detect : ∀ t, (∀ y, Reflection.factor a K i y * view t y = view t y) → g • t = t)
      (expr : Generated (Reflection.tested a K b) P D (view x)) : Realized cut b g x

theorem Realized.lower {cut b : ℕ} {g : L} {x : T} (h : Realized cut b g x)
    (moved : g • x ≠ x) : cut ≤ b := by
  cases h with
  | linear V U K d h A P D hp hd length view detect expr =>
    have hn := mt (detect x) moved
    unfold Supported at hn
    push Not at hn
    obtain ⟨y,hy,hw⟩ := hn
    have hh := A.unbalanced hp hd h expr hy hw
    omega
  | orthogonal V U K a i P D hp hd view detect expr =>
    exact Reflection.bound a i hp hd expr (not_forall.mp (mt (detect x) moved))

def Fixes (S : Set L) (W : Set T) := ∀ g ∈ S, ∀ x ∈ W, g • x = x

theorem fixes_closure {S : Set L} {x : T} (h : ∀ g ∈ S, g • x = x) :
    ∀ g ∈ Subgroup.closure S, g • x = x := by
  intro g hg
  induction hg using Subgroup.closure_induction with
  | mem g h' => exact h _ h'
  | one => exact one_smul _ _
  | mul a b _ _ ha hb => rw [mul_smul,hb,ha]
  | inv a _ ha => exact (inv_smul_eq_iff.mpr ha.symm)

/-- H is the Hodge group inside the full Lefschetz group L.
The index I labels all candidate determinant tests, including any
that happen to fix the target. Stab b is the restriction to L of
the stabilizer of the chosen inputs. The adjustment assumption
allows a product of Hodge elements and the residual transformations
of omitted factors. -/
structure Profile (L T I : Type*) [Group L] [MulAction L T] where
  H : Subgroup L
  target : Set T
  hodge : Fixes (H:Set L) target
  cost : I → ℕ
  even : ∀ i, Even (cost i)
  test : I → Set L
  generated : ℕ → T → Prop
  pairs : (∀ x ∈ target, generated 2 x) ↔ Fixes (Set.univ : Set L) target
  joint : ∀ i g, g ∈ test i → ∀ x ∈ target, ∀ b, generated b x → Realized (cost i) b g x
  stab : ℕ → Set L
  recognize : ∀ b, 4 ≤ b → Even b → ∀ x ∈ target, (∀ g ∈ stab b, g • x = x) → generated b x
  adjust : ∀ b, 4 ≤ b → Even b → stab b ⊆
    ↑(Subgroup.closure ((H:Set L) ∪ {g | ∃ i, b < cost i ∧ g ∈ test i}))

namespace Profile
variable {I : Type*} (P : Profile L T I)

def enough (b : ℕ) := ∀ x ∈ P.target, P.generated b x

theorem required {b : ℕ} (h : P.enough b) (i : I) (hn : ¬ Fixes (P.test i) P.target) :
    P.cost i ≤ b := by
  unfold Fixes at hn
  push Not at hn
  obtain ⟨g,hg,x,hx,he⟩ := hn
  exact (P.joint i g hg x hx b (h x hx)).lower he

theorem sufficient {b : ℕ} (hb : 4 ≤ b) (he : Even b)
    (h : ∀ i, ¬ Fixes (P.test i) P.target → P.cost i ≤ b) : P.enough b := by
  intro x hx
  apply P.recognize b hb he x hx
  intro g hg
  apply fixes_closure _ _ (P.adjust b hb he hg)
  rintro t (ht|⟨i,hi,ht⟩)
  · exact P.hodge t ht x hx
  have hh : Fixes (P.test i) P.target := by
    by_contra hn
    exact (h i hn).not_gt hi
  exact hh t ht x hx

end Profile
end Nilsson.FourSharp

#print axioms Nilsson.FourSharp.Realized.lower
#print axioms Nilsson.FourSharp.Profile.required
#print axioms Nilsson.FourSharp.Profile.sufficient
