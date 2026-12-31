module

public import Nilsson.FiniteCycleDimension
public import Nilsson.FiniteCycleReflection
public import Mathlib.Data.Nat.Choose.Cast

/-!
# Recovering the Lie dimension in equation (last)

The linear map to the complementary infinitesimal action has kernel
identified with its operators on E, by faithfulness. The calculated
Lie generators fill this kernel, and rank-nullity supplies the rest.
-/

@[expose] public section
noncomputable section
namespace Nilsson.FiniteCycle

open Module Finset
open scoped Classical

variable {K E I : Type*} [Field K] [CharZero K] [AddCommGroup E] [Module K E]
    [Fintype I] [LinearOrder I]

theorem strict_card (I : Type*) [Fintype I] [LinearOrder I] :
    Fintype.card {p : I × I // p.1 < p.2} = (Fintype.card I).choose 2 := by
  rw [Fintype.card_subtype]
  simpa only [univ_product_univ,card_univ] using
    (Finset.card_product_filter_lt (s := (univ : Finset I)))

theorem upper_card (P : Pairing K E) (I : Type*) [Fintype I] [LinearOrder I]
    (r : ℕ) (hε : P.ε = (-1:K)^r) :
    (Fintype.card (P.Upper I):ℝ) = g r (Fintype.card I) := by
  have he : P.ε = -1 ↔ ¬Even r := by
    rw [hε,neg_one_pow_eq_ite]
    split <;> simp_all
    norm_num
  unfold g
  rw [neg_one_pow_eq_ite]
  split
  next h =>
    have h' := mt he.mp (not_not.mpr h)
    have ht : Fintype.card (P.Upper I) = (Fintype.card I).choose 2 := by
      rw [← strict_card I]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ => by simp [h'])
    rw [ht,Nat.cast_choose_two]
  next h =>
    have h' := he.mpr h
    let e : P.Upper I ≃ {p : I × I // ¬p.1 < p.2} :=
      Equiv.subtypeEquiv (Equiv.prodComm _ _) fun p => by simp [h',le_iff_lt_or_eq]
    have ht : Fintype.card (P.Upper I) + (Fintype.card I).choose 2 =
        Fintype.card I * Fintype.card I := by
      rw [Fintype.card_congr e,Fintype.card_subtype_compl,strict_card,Fintype.card_prod]
      have hh := Fintype.card_subtype_le (fun p : I × I => p.1 < p.2)
      rw [strict_card,Fintype.card_prod] at hh
      omega
    have hc := congrArg (Nat.cast (R:=ℝ)) ht
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_choose_two] at hc
    linarith

namespace ClassicalData

variable [FiniteDimensional K E] {P : Pairing K E} {V : Submodule K E}
    {G H : Subgroup (E ≃ₗ[K] E)} {L : Submodule K (End K E)} (A : ClassicalData P V G H L)

include A in
theorem dimension (size : finrank K E < 2 * finrank K V)
    (nondeg : Function.Injective P.B) (skew : ∀ T ∈ L, P.Skew T)
    (r : ℕ) (hε : P.ε = (-1:K)^r) : (finrank K L:ℝ) = g r (finrank K E) := by
  have he := P.rank (Module.finBasis K E) nondeg L
    (fun T => ⟨skew T,A.all_skew size nondeg T⟩)
  rw [he,upper_card P _ r hε,Fintype.card_fin]

include A in
theorem last {U W : Type*} [AddCommGroup U] [Module K U] [FiniteDimensional K U]
    [AddCommGroup W] [Module K W]
    (size : finrank K E < 2 * finrank K V)
    (nondeg : Function.Injective P.B) (skew : ∀ T ∈ L, P.Skew T)
    (r : ℕ) (hε : P.ε = (-1:K)^r) (π : U →ₗ[K] W) (faithful : π.ker ≃ₗ[K] L) :
    (finrank K U:ℝ) = g r (finrank K E) + finrank K π.range := by
  rw [← π.finrank_range_add_finrank_ker,faithful.finrank_eq,Nat.cast_add,
    A.dimension size nondeg skew r hε,add_comm]

end ClassicalData
end Nilsson.FiniteCycle

#print axioms Nilsson.FiniteCycle.upper_card
#print axioms Nilsson.FiniteCycle.ClassicalData.dimension
#print axioms Nilsson.FiniteCycle.ClassicalData.last
