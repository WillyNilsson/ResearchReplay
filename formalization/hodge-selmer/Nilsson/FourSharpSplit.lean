module

public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Basic.Finite.Defs

/-!
# The derived Lefschetz group test for generation by split determinants

Length-two tensors have already imposed the Lefschetz group. Each
available determinant line then imposes the kernel of a character.
We first handle arbitrary auxiliary products and then one fixed list
with the CM companions.
-/

@[expose] public section
noncomputable section
namespace Nilsson.FourSharp.Split

open scoped commutatorElement

variable {L K T : Type*} [Group L] [CommGroup K] [MulAction L T]

def Fixed (H : Subgroup L) (x : T) : Prop := ∀ g ∈ H, g • x = x

theorem character {M : Type*} [Group M] (χ : M →* K) (N : Subgroup M) :
    ⁅N,N⁆ ≤ χ.ker := by
  apply Subgroup.commutator_le.mpr
  intro a _ b _
  rw [MonoidHom.mem_ker,map_commutatorElement,commutatorElement_def]
  rw [mul_right_comm _ (χ b),mul_inv_cancel,one_mul,mul_inv_cancel]

/-- M is the full Lefschetz group on an auxiliary product. The
restriction π reaches the connected group C on the original variety.
The lines index only the selected split inputs on this product. -/
structure ListData (L K T : Type*) [Group L] [CommGroup K] [MulAction L T]
    (C : Subgroup L) where
  M : Type
  [group : Group M]
  π : M →* L
  reaches : C ≤ π.range
  J : Type
  [finite : Finite J]
  χ : J → M →* K
  generated : T → Prop
  recognition : ∀ x, generated x ↔ ∀ g, (∀ j, χ j g = 1) → π g • x = x

attribute [local instance] ListData.group ListData.finite

variable {C H : Subgroup L}

theorem necessary (P : ListData L K T C) {x : T} (h : P.generated x) : Fixed ⁅C,C⁆ x := by
  intro g hg
  have he : ⁅C,C⁆ ≤ (commutator P.M).map P.π := by
    rw [map_commutator_eq]
    exact Subgroup.commutator_mono P.reaches P.reaches
  obtain ⟨z,hz,rfl⟩ := he hg
  apply (P.recognition x).mp h
  exact fun j => character (P.χ j) ⊤ hz

/-- The selected list supplies a companion for every irreducible
type i. Its determinant character is the product of the original
determinant and the CM character. Normalization matches the CM
characters by a joint Hodge group element. -/
structure Companions (P : ListData L K T C) (H : Subgroup L) where
  I : Type
  det : I → L →* K
  classical : ∀ g, (∀ i, det i g = 1) → g ∈ ⁅C,C⁆
  cm : I → P.M →* K
  split : I → P.J
  factors : ∀ g i, P.χ (split i) g = det i (P.π g) * cm i g
  normalize : ∀ g, (∀ j, P.χ j g = 1) →
    ∃ h, P.π h ∈ H ∧ (∀ j, P.χ j h = 1) ∧ ∀ i, cm i h = cm i g

theorem Companions.adjust {P : ListData L K T C} (A : Companions P H)
    (g : P.M) (hg : ∀ j, P.χ j g = 1) :
    ∃ h ∈ H, h⁻¹ * P.π g ∈ ⁅C,C⁆ := by
  obtain ⟨h,hh,hs,hc⟩ := A.normalize g hg
  refine ⟨P.π h,hh,A.classical _ ?_⟩
  intro i
  have he : A.det i (P.π h) = A.det i (P.π g) := by
    apply mul_right_cancel (b:=A.cm i g)
    rw [← A.factors g i,← hc i,← A.factors h i,hs,hg]
  rw [map_mul,map_inv,he,inv_mul_cancel]

theorem Companions.sufficient {P : ListData L K T C} (A : Companions P H)
    {x : T} (hx : Fixed H x) (h : Fixed ⁅C,C⁆ x) : P.generated x := by
  apply (P.recognition x).mpr
  intro g hg
  obtain ⟨t,ht,he⟩ := A.adjust g hg
  calc
    _ = t • ((t⁻¹ * P.π g) • x) := by rw [← mul_smul,mul_inv_cancel_left]
    _ = x := by rw [h _ he,hx t ht]

/-- Theorem splitonly. The witness p₀ works simultaneously for every
Hodge tensor. The other lists may use arbitrary auxiliary products. -/
theorem splitonly {R : Type*} (P : R → ListData L K T C) (p₀ : R)
    (A : Companions (P p₀) H) {x : T} (hx : Fixed H x) :
    ((∃ p, (P p).generated x) ↔ Fixed ⁅C,C⁆ x) ∧
    (Fixed ⁅C,C⁆ x → (P p₀).generated x) :=
  ⟨⟨fun ⟨p,h⟩ => necessary (P p) h,fun h => ⟨p₀,A.sufficient hx h⟩⟩,A.sufficient hx⟩

theorem all_powers {R : Type*} (P : R → ListData L K T C) (p₀ : R)
    (A : Companions (P p₀) H) (connected : H ≤ C)
    (perfect : ⁅⁅C,C⁆,⁅C,C⁆⁆ = ⁅C,C⁆)
    (detect : ∀ g : L, (∀ x : T, Fixed H x → g • x = x) → g ∈ H) :
    (∀ x : T, Fixed H x → ∃ p, (P p).generated x) ↔ ⁅H,H⁆ = ⁅C,C⁆ := by
  constructor
  · intro h
    have le : ⁅C,C⁆ ≤ H := fun g hg => detect g fun x hx =>
      ((splitonly P p₀ A hx).1.mp (h x hx)) g hg
    apply le_antisymm (Subgroup.commutator_mono connected connected)
    exact perfect ▸ Subgroup.commutator_mono le le
  intro he x hx
  apply (splitonly P p₀ A hx).1.mpr
  rw [← he]
  exact fun g hg => hx g (H.commutator_le_self hg)

end Nilsson.FourSharp.Split

#print axioms Nilsson.FourSharp.Split.necessary
#print axioms Nilsson.FourSharp.Split.Companions.adjust
#print axioms Nilsson.FourSharp.Split.splitonly
#print axioms Nilsson.FourSharp.Split.all_powers
