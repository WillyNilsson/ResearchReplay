module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The finite identity for quadratic base change

For the notation of `selmer-number-fields/fields.tex`, the group `W` is the
intersection over the ground field, `V` the space over its quadratic extension.
The restrictions on the maps are explicit inputs to `basechange_characters`.
-/

public section

namespace Nilsson

open Module
open scoped Classical

noncomputable section

private theorem bit_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  have ha := a.val_lt
  have h : a.val = 0 ∨ a.val = 1 := by omega
  rw [← ZMod.natCast_zmod_val a]
  rcases h with h | h <;> simp [h]

/-- The nontrivial real additive character of `ZMod 2`. -/
def pairingSign (a : ZMod 2) : ℝ := if a = 0 then 1 else -1

private theorem pairingSign_toggle (a : ZMod 2) : pairingSign (a + 1) = -pairingSign a := by
  rcases bit_cases a with rfl | rfl <;> simp [pairingSign, CharTwo.add_self_eq_zero]

variable {W : Type*} [AddCommGroup W] [Module (ZMod 2) W] [Fintype W]

/-- Orthogonality in the second variable, with no alternating hypothesis. -/
theorem sum_pairing_sign (C : W →ₗ[ZMod 2] W →ₗ[ZMod 2] ZMod 2) :
    (∑ x, ∑ y, pairingSign (C x y)) =
      (Nat.card (LinearMap.ker C) : ℝ) * Nat.card W := by
  have row (x : W) :
      ∑ y, pairingSign (C x y) = (if x ∈ LinearMap.ker C then 1 else 0) * (Nat.card W : ℝ) := by
    by_cases h : C x = 0
    · simp [LinearMap.mem_ker, h, pairingSign, Nat.card_eq_fintype_card]
    obtain ⟨z, hz⟩ := DFunLike.ne_iff.mp h
    have hz' : C x z = 1 := (bit_cases _).resolve_left hz
    have hsum := Equiv.sum_comp (Equiv.addRight z) (fun y => pairingSign (C x y))
    simp only [Equiv.coe_addRight, map_add, hz', pairingSign_toggle, Finset.sum_neg_distrib] at hsum
    rw [ite_eq_right (mt LinearMap.mem_ker.mp h), zero_mul]
    linarith
  simp_rw [row]
  rw [← Finset.sum_mul, Finset.sum_boole, Nat.card_eq_fintype_card (α := ↥(LinearMap.ker C)),
    Fintype.card_subtype]

/-- Real count of linearly independent ordered pairs with specified value. -/
def independentPairCount (C : W →ₗ[ZMod 2] W →ₗ[ZMod 2] ZMod 2) (t : ZMod 2) : ℝ :=
  ∑ x, ∑ y, if LinearIndependent (ZMod 2) ![x, y] ∧ C x y = t then 1 else 0

omit [Fintype W] in
private theorem pair_independent_iff (x y : W) :
    LinearIndependent (ZMod 2) ![x, y] ↔ x ≠ 0 ∧ y ≠ 0 ∧ y ≠ x := by
  by_cases hx : x = 0
  · exact iff_of_false (fun h => h.ne_zero 0 hx) (fun h => h.1 hx)
  rw [LinearIndependent.pair_iff' hx]
  constructor
  · intro h
    exact ⟨hx, by simpa [ne_comm] using h 0, by simpa [ne_comm] using h 1⟩
  · rintro ⟨_, hy, hxy⟩ a
    rcases bit_cases a with rfl | rfl
    · simpa only [zero_smul] using hy.symm
    · simpa only [one_smul] using hxy.symm

/-- An alternating pairing is zero on all dependent ordered pairs. Splitting
these off leaves the difference of the two independent-pair counts. -/
theorem signed_pairs_split (C : W →ₗ[ZMod 2] W →ₗ[ZMod 2] ZMod 2)
    (alt : ∀ x, C x x = 0) :
    (∑ x, ∑ y, pairingSign (C x y)) =
      1 + 3 * ((Nat.card W : ℝ) - 1) + independentPairCount C 0 - independentPairCount C 1 := by
  let dep (x y : W) : ℝ :=
    if x = 0 then 1 else (if y = 0 then 1 else 0) + (if y = x then 1 else 0)
  have hdep : ∑ x, ∑ y, dep x y = 1 + 3 * ((Nat.card W : ℝ) - 1) := by
    have row (x : W) :
        ∑ y, dep x y = 2 + (if x = 0 then (Fintype.card W : ℝ) - 2 else 0) := by
      by_cases hx : x = 0
      · simp [dep, hx]
      · simp [dep, hx, Finset.sum_add_distrib, one_add_one_eq_two]
    simp_rw [row]
    rw [Finset.sum_add_distrib, Fintype.sum_ite_eq', Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, Nat.card_eq_fintype_card]
    ring
  have term (x y : W) :
      pairingSign (C x y) = dep x y +
        (if LinearIndependent (ZMod 2) ![x, y] ∧ C x y = 0 then 1 else 0) -
        (if LinearIndependent (ZMod 2) ![x, y] ∧ C x y = 1 then 1 else 0) := by
    rw [pair_independent_iff]
    by_cases hx : x = 0
    · simp [pairingSign, hx, dep]
    by_cases hy : y = 0
    · simp [pairingSign, hy, hx, dep, Ne.symm hx]
    by_cases he : y = x
    · simp [he, hx, dep, pairingSign, alt]
    rcases bit_cases (C x y) with hz | hz <;> simp [hz, hx, hy, he, dep, pairingSign]
  simp_rw [term]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, hdep, independentPairCount]

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Finite V]

/-- Restriction is injective, restriction after corestriction is `1 + σ`,
the sum condition gives the fixed order, and Kramer's image theorem identifies
the radical. These are the arithmetic inputs to equation `eq:basechars`. -/
theorem basechange_characters (b : ℕ)
    (σ : V →ₗ[ZMod 2] V) (res : W →ₗ[ZMod 2] V) (cor : V →ₗ[ZMod 2] W)
    (C : W →ₗ[ZMod 2] W →ₗ[ZMod 2] ZMod 2)
    (hinj : Function.Injective res)
    (htrace : ∀ v, res (cor v) = v + σ v)
    (hfixed : Nat.card {v // σ v = v} = 2 ^ b * Nat.card W)
    (himage : LinearMap.range cor = LinearMap.ker C) :
    Nat.card V = 2 ^ b * Nat.card W * Nat.card (LinearMap.ker C) ∧
    (Nat.card V : ℝ) = 2 ^ b * ∑ x, ∑ y, pairingSign (C x y) := by
  have hker : Nat.card (LinearMap.ker cor) = Nat.card {v // σ v = v} := by
    apply Nat.card_congr
    refine Equiv.subtypeEquivRight ?_
    intro v
    have hv : v + v = 0 := by
      have h := congrArg (fun c : ZMod 2 => c • v) (CharTwo.add_self_eq_zero (1 : ZMod 2))
      simpa only [add_smul, one_smul, zero_smul] using h
    change cor v = 0 ↔ σ v = v
    rw [← hinj.eq_iff, htrace, map_zero]
    exact ⟨fun h => add_left_cancel (h.trans hv.symm), fun h => by rw [h, hv]⟩
  have hcard : Nat.card V = Nat.card (LinearMap.range cor) * Nat.card (LinearMap.ker cor) := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2) (V := V),
      Module.natCard_eq_pow_finrank (K := ZMod 2) (V := LinearMap.range cor),
      Module.natCard_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker cor),
      ← pow_add, cor.finrank_range_add_finrank_ker]
  rw [hker, hfixed, himage, mul_comm] at hcard
  refine ⟨hcard, ?_⟩
  rw [sum_pairing_sign, hcard]
  push_cast
  ring

end
end Nilsson
