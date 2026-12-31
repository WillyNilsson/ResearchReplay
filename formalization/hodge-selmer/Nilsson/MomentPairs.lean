module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.GroupTheory.Index
public import Mathlib.Data.Set.Card
import Mathlib.Tactic.Ring

/-!
# Many independent pairs with one locally trivial member

Let φ be localization at the chosen prime. A pair (x,y) is useful
when y is in its kernel and x,y are linearly independent. We count
these pairs exactly and obtain a uniform lower bound in terms of the
square of the global group order.
-/

@[expose] public section
noncomputable section

namespace Nilsson.Moment
open Finset
open scoped Classical

variable {K L : Type*} [AddCommGroup K] [AddCommGroup L]
  [Module (ZMod 2) K] [Module (ZMod 2) L]

def Pair (φ : K →ₗ[ZMod 2] L) :=
  {z : K × K // φ z.2 = 0 ∧ LinearIndependent (ZMod 2) ![z.1,z.2]}

instance (φ : K →ₗ[ZMod 2] L) [Finite K] : Finite (Pair φ) := by
  unfold Pair
  infer_instance

private theorem indep (x y : K) :
    LinearIndependent (ZMod 2) ![x,y] ↔ y ≠ 0 ∧ x ∉ ({0,y} : Set K) := by
  by_cases hx : x = 0
  · subst x
    exact iff_of_false (fun h => h.ne_zero 0 rfl) (by simp)
  rw [LinearIndependent.pair_iff' hx]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or, hx, not_false_eq_true,
    true_and]
  constructor
  · intro h
    exact ⟨by simpa [ne_comm] using h 0, by simpa using h 1⟩
  rintro ⟨hy,hxy⟩ a
  have ha : a = 0 ∨ a = 1 := (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) a
  rcases ha with rfl | rfl
  · simpa only [zero_smul] using hy.symm
  · simpa only [one_smul] using hxy

private def pairsEquiv (φ : K →ₗ[ZMod 2] L) :
    Pair φ ≃ Σ y : {y : LinearMap.ker φ // y ≠ 0}, {x : K // x ∉ ({0,y.val.val} : Set K)} where
  toFun z :=
    ⟨⟨⟨z.val.2,z.property.1⟩, fun h => ((indep _ _).mp z.property.2).1
      (congrArg Subtype.val h)⟩,
      ⟨z.val.1, ((indep _ _).mp z.property.2).2⟩⟩
  invFun z :=
    ⟨⟨z.2.val,z.1.val.val⟩,z.1.val.property,(indep _ _).mpr
      ⟨fun h => z.1.property (Subtype.ext h),z.2.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [Finite K]

theorem pair_count (φ : K →ₗ[ZMod 2] L) :
    Nat.card (Pair φ) = (Nat.card (LinearMap.ker φ) - 1) * (Nat.card K - 2) := by
  let := Fintype.ofFinite K
  let := Fintype.ofFinite (LinearMap.ker φ)
  rw [Nat.card_congr (pairsEquiv φ), Nat.card_sigma]
  have hc (y : {y : LinearMap.ker φ // y ≠ 0}) :
      Nat.card {x : K // x ∉ ({0,y.val.val} : Set K)} = Nat.card K - 2 := by
    have hy : (0 : K) ≠ y.val.val := fun h => y.property (Subtype.ext h.symm)
    change (({0,y.val.val} : Set K)ᶜ).ncard = Nat.card K - 2
    rw [Set.ncard_compl, Set.ncard_pair hy]
  simp_rw [hc]
  rw [sum_const, smul_eq_mul, card_univ, Fintype.card_subtype_compl (fun y => y = 0),
    Fintype.card_subtype_eq, Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]


/-- k²/16 pairs suffice once the local Kummer space has at most four elements
and the global group has at least eight. -/
theorem many_pairs (φ : K →ₗ[ZMod 2] L) [Finite L]
    (hK : 8 ≤ Nat.card K) (hL : Nat.card L ≤ 4) :
    Nat.card K ^ 2 ≤ 16 * Nat.card (Pair φ) := by
  let f := φ.toAddMonoidHom
  have hr : Nat.card f.range ≤ Nat.card L :=
    Nat.card_le_card_of_injective _ Subtype.val_injective
  have h : Nat.card K ≤ Nat.card (LinearMap.ker φ) * 4 := by
    refine le_trans (le_of_eq (AddSubgroup.card_ker_mul_card_range f).symm) ?_
    exact Nat.mul_le_mul_left _ (hr.trans hL)
  rw [pair_count]
  calc
    _ ≤ (8 * (Nat.card (LinearMap.ker φ) - 1)) * (2 * (Nat.card K - 2)) := by
      rw [sq]
      exact Nat.mul_le_mul (by omega) (by omega)
    _ = _ := by ring


variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

/-- The strong classes A are drawn in the ambient global cohomology space.
They may lie outside the ordinary Selmer subgroup ι(K). -/
abbrev StrongPair (φ : K →ₗ[ZMod 2] L) (ι : K →ₗ[ZMod 2] V) (A : Finset V) :=
  Σ y : {y : LinearMap.ker φ // y ≠ 0},
    {x : ↥A // LinearIndependent (ZMod 2) ![x.val,ι y.val.val]}

private theorem strong_fiber (A : Finset V) {y : V} (hy : y ≠ 0) :
    A.card - 2 ≤ Nat.card {x : ↥A // LinearIndependent (ZMod 2) ![x.val,y]} := by
  let T := A \ {0,y}
  let f : ↥T → {x : ↥A // LinearIndependent (ZMod 2) ![x.val,y]} := fun x =>
    ⟨⟨x.val,(mem_sdiff.mp x.property).1⟩,
      (indep _ _).mpr ⟨hy,by simpa using (mem_sdiff.mp x.property).2⟩⟩
  have hinj : Function.Injective f := by
    intro x z he
    apply Subtype.ext
    change (f x).val.val = (f z).val.val
    rw [he]
  have hc := Nat.card_le_card_of_injective f hinj
  rw [Nat.card_eq_fintype_card, Fintype.card_coe] at hc
  have he : ({0,y} : Finset V).card = 2 := by simp [hy.symm]
  exact le_trans (by rw [← he]; exact le_card_sdiff _ _) hc

/-- The version required by Lemma change allows just k/2 strong classes
anywhere in the ambient group. -/
theorem many_strong_pairs (φ : K →ₗ[ZMod 2] L) (ι : K →ₗ[ZMod 2] V)
    (hi : Function.Injective ι) (A : Finset V) (hA : Nat.card K ≤ 2 * A.card)
    [Finite L] (hK : 8 ≤ Nat.card K) (hL : Nat.card L ≤ 4) :
    Nat.card K ^ 2 ≤ 32 * Nat.card (StrongPair φ ι A) := by
  let := Fintype.ofFinite (LinearMap.ker φ)
  let f := φ.toAddMonoidHom
  have hr : Nat.card f.range ≤ Nat.card L :=
    Nat.card_le_card_of_injective _ Subtype.val_injective
  have h : Nat.card K ≤ Nat.card (LinearMap.ker φ) * 4 := by
    refine le_trans (le_of_eq (AddSubgroup.card_ker_mul_card_range f).symm) ?_
    exact Nat.mul_le_mul_left _ (hr.trans hL)
  have hc : (Nat.card (LinearMap.ker φ) - 1) * (A.card - 2) ≤
      Nat.card (StrongPair φ ι A) := by
    rw [Nat.card_sigma]
    calc
      _ = ∑ _y : {y : LinearMap.ker φ // y ≠ 0}, (A.card - 2) := by
        rw [sum_const, smul_eq_mul, card_univ, Fintype.card_subtype_compl (fun y => y = 0),
          Fintype.card_subtype_eq, Nat.card_eq_fintype_card]
      _ ≤ _ := by
        apply sum_le_sum
        intro y _
        refine strong_fiber _ ?_
        intro he
        exact y.property (Subtype.ext (hi (he.trans (map_zero ι).symm)))
  calc
    _ ≤ (8 * (Nat.card (LinearMap.ker φ) - 1)) * (4 * (A.card - 2)) := by
      rw [sq]
      exact Nat.mul_le_mul (by omega) (by omega)
    _ = 32 * ((Nat.card (LinearMap.ker φ) - 1) * (A.card - 2)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hc

end Nilsson.Moment
end
