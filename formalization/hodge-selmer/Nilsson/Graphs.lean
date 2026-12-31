module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Ring

/-! # Two-variable count and union bound in Lemma `lem:graphs` -/

public section

namespace Nilsson

open scoped Classical

variable {U H : Type*} [AddCommGroup U] [Module (ZMod 2) U]
    [AddCommGroup H] [Module (ZMod 2) H]

section Pair
variable [Fintype U]

private theorem offset_bound (L : U →ₗ[ZMod 2] H) (a : H) :
    (∑ z, if L z + a = 0 then 1 else 0) ≤ ∑ z, if L z = 0 then 1 else 0 := by
  by_cases h : ∃ t, L t + a = 0
  · obtain ⟨t, ht⟩ := h
    rw [← Equiv.sum_comp (Equiv.addRight t) (fun z => if L z + a = 0 then 1 else 0)]
    simp only [Equiv.coe_addRight, map_add, add_assoc, ht, add_zero, le_refl]
  · push Not at h
    simp [h]

private theorem kernel_bound (B : U →ₗ[ZMod 2] U →ₗ[ZMod 2] H)
    (hB : ∀ z u, LinearIndependent (ZMod 2) ![z,u] → B z u ≠ 0)
    (z : U) (hz : z ≠ 0) :
    (∑ u, if B z u = 0 then 1 else 0) ≤ 2 := by
  calc
    _ ≤ ∑ u, ((if u = 0 then 1 else 0) + (if u = z then 1 else 0)) := by
      apply Finset.sum_le_sum
      intro u _
      by_cases h : B z u = 0
      · have hi : ¬ LinearIndependent (ZMod 2) ![z,u] := fun hi => hB z u hi h
        rw [LinearIndependent.pair_iff' hz, not_forall] at hi
        obtain ⟨a, ha⟩ := hi
        have ha' := not_ne_iff.mp ha
        rcases (show ∀ x : ZMod 2, x = 0 ∨ x = 1 by decide) a with rfl | rfl
        · rw [zero_smul] at ha'
          rw [ite_eq_left h]; simp [← ha']
        · rw [one_smul] at ha'
          rw [ite_eq_left h]; simp [← ha']
      · simp [h]
    _ = 2 := by simp [Finset.sum_add_distrib]

/-- Arbitrary affine perturbations produce at most `3 |U|` zeros among all
pairs `(z,u)`. Only detection of independent pairs is needed. -/
theorem graph_pair_bound (B : U →ₗ[ZMod 2] U →ₗ[ZMod 2] H)
    (hB : ∀ z u, LinearIndependent (ZMod 2) ![z,u] → B z u ≠ 0)
    (T S : U →ₗ[ZMod 2] H) (c : H) :
    (∑ u, ∑ z, if B z u + T z + S u + c = 0 then 1 else 0) ≤ 3 * Fintype.card U := by
  calc
    _ ≤ ∑ u, ∑ z, if B z u + T z = 0 then 1 else 0 := by
      apply Finset.sum_le_sum
      intro u _
      simpa only [LinearMap.add_apply, LinearMap.flip_apply, add_assoc] using!
        offset_bound (B.flip u + T) (S u + c)
    _ = ∑ z, ∑ u, if B z u + T z = 0 then 1 else 0 := Finset.sum_comm
    _ ≤ ∑ z : U, ((if z = 0 then Fintype.card U else 0) + 2) := by
      apply Finset.sum_le_sum
      intro z _
      by_cases hz : z = 0
      · simp [hz]
      · rw [ite_eq_right hz, zero_add]
        exact (offset_bound (B z) (T z)).trans (kernel_bound B hB z hz)
    _ = _ := by
      rw [Finset.sum_add_distrib, Fintype.sum_ite_eq', Finset.sum_const,
        Finset.card_univ, smul_eq_mul]
      ring

end Pair

variable {X Ω : Type*} [Finite U] [AddCommGroup X] [Finite X] [Finite Ω]

/-- Translation averaging avoids any independence assumption between bad
events. The first quantifier of `hf` selects a pair of free directions for
each witness. The affine terms may depend on the starting map. -/
theorem graph_union (B : U →ₗ[ZMod 2] U →ₗ[ZMod 2] H)
    (hB : ∀ z u, LinearIndependent (ZMod 2) ![z,u] → B z u ≠ 0)
    (F : Ω → X → H)
    (hf : ∀ ω, ∃ move : U → U → X, ∀ x, ∃ T S : U →ₗ[ZMod 2] H,
      ∃ c : H, ∀ z u, F ω (x + move z u) = B z u + T z + S u + c) :
    Nat.card {x // ∃ ω, F ω x = 0} * Nat.card U ≤ 3 * Nat.card Ω * Nat.card X := by
  let := Fintype.ofFinite U
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Ω
  let hit (ω : Ω) (x : X) := if F ω x = 0 then 1 else 0
  have one (ω : Ω) : (∑ x, hit ω x) * Fintype.card U ≤ 3 * Fintype.card X := by
    obtain ⟨move, hm⟩ := hf ω
    apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α := U))
    calc
      _ = ∑ u, ∑ z, ∑ x, hit ω (x + move z u) := by
        have eq (z u : U) : ∑ x, hit ω (x + move z u) = ∑ x, hit ω x :=
          Equiv.sum_comp (Equiv.addRight (move z u)) (hit ω)
        simp only [eq, Finset.sum_const, Finset.card_univ, smul_eq_mul]
        ring
      _ = ∑ x, ∑ u, ∑ z, hit ω (x + move z u) := by
        rw [Finset.sum_comm (f := fun x u => ∑ z, hit ω (x + move z u))]
        exact Fintype.sum_congr _ _ fun _ => Finset.sum_comm
      _ ≤ ∑ _x : X, 3 * Fintype.card U := by
        apply Finset.sum_le_sum
        intro x _
        obtain ⟨T, S, c, he⟩ := hm x
        simp only [hit, he]
        exact graph_pair_bound B hB T S c
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]; ring
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  calc
    _ ≤ (∑ x, ∑ ω, hit ω x) * Fintype.card U := by
      apply Nat.mul_le_mul_right
      apply Finset.sum_le_sum
      intro x _
      split
      · next h =>
          obtain ⟨ω, hω⟩ := h
          have h := Finset.single_le_sum (f := fun i => hit i x) (s := Finset.univ)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ ω)
          simpa only [hit, hω, ite_true] using h
      · exact Nat.zero_le _
    _ = ∑ ω, (∑ x, hit ω x) * Fintype.card U := by rw [Finset.sum_comm, Finset.sum_mul]
    _ ≤ ∑ _ : Ω, 3 * Fintype.card X := Finset.sum_le_sum fun ω _ => one ω
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]; ring

end Nilsson
