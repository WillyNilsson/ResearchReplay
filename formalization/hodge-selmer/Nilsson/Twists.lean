module

public import Nilsson.Quotient
public import Nilsson.Count
public import Mathlib.Algebra.Field.ZMod

/-! Transfer from uniform matrices to conditional rank with a forced part. -/

public section
namespace Nilsson
open LinearMap Module

variable {k V A W : Type*} [Field k]
  [AddCommGroup V] [Module k V] [AddCommGroup A] [Module k A]
  [AddCommGroup W] [Module k W]
  (p : V →ₗ[k] A) (T : V →ₗ[k] W)

section Finite
variable [Finite V] [Finite W]

theorem gap_eq (h : Set.InjOn T (ker p : Set V)) :
    Nat.dist (finrank k V) (finrank k W) =
    Nat.dist (finrank k (V ⧸ ker p)) (finrank k (W ⧸ forced p T)) := by
  have he := (forcedEquiv p T h).finrank_eq
  have hp := (ker p).finrank_quotient_add_finrank
  have ht := (forced p T).finrank_quotient_add_finrank
  unfold Nat.dist
  omega

omit [Finite W] in
/-- Exact reduction for every set of ranks, including the deficient ranks. -/
theorem conditional_rank_law (h : Set.InjOn T (ker p : Set V)) (P : ℕ → Prop) :
    Nat.card {u : A →ₗ[k] W // P (finrank k (range (T + u.comp p)))} =
    Nat.card {f : (V ⧸ ker p) →ₗ[k] (W ⧸ forced p T) //
      P (finrank k (range f) + finrank k (ker p))} * Nat.card (ker (noise p T)) := by
  rw [← induced_event_card p T (fun f => P (finrank k (range f) + finrank k (ker p)))]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun u => by rw [rank_formula p T u h])

theorem conditional_bad_card (h : Set.InjOn T (ker p : Set V)) :
    Nat.card {u : A →ₗ[k] W // finrank k (range (T + u.comp p)) <
      min (finrank k V) (finrank k W)} =
    Nat.card {f : (V ⧸ ker p) →ₗ[k] (W ⧸ forced p T) // finrank k (range f) <
      min (finrank k (V ⧸ ker p)) (finrank k (W ⧸ forced p T))} *
      Nat.card (ker (noise p T)) := by
  rw [← induced_event_card p T (fun f => finrank k (range f) <
    min (finrank k (V ⧸ ker p)) (finrank k (W ⧸ forced p T)))]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun u => bad_iff p T u h)

variable [Finite k]

/-- Failure probability is at most q^(-|dim V - dim W|), written without division. -/
theorem conditional_rank_bound (h : Set.InjOn T (ker p : Set V)) :
    Nat.card {u : A →ₗ[k] W // finrank k (range (T + u.comp p)) <
      min (finrank k V) (finrank k W)} *
      Nat.card k ^ Nat.dist (finrank k V) (finrank k W) ≤ Nat.card (A →ₗ[k] W) := by
  rw [conditional_bad_card p T h, gap_eq p T h, all_card p T, Nat.mul_right_comm]
  let : Finite (V ⧸ ker p) := Finite.of_surjective _ (ker p).mkQ_surjective
  let : Finite (W ⧸ forced p T) := Finite.of_surjective _ (forced p T).mkQ_surjective
  exact Nat.mul_le_mul_right _ (uniform_rank_bound k (V ⧸ ker p) (W ⧸ forced p T))

end Finite

theorem binary_conditional_rank_bound
    [Module (ZMod 2) V] [Module (ZMod 2) W] [Module (ZMod 2) A]
    [Finite V] [Finite A] [Finite W]
    (p : V →ₗ[ZMod 2] A) (T : V →ₗ[ZMod 2] W) (h : Set.InjOn T (ker p : Set V)) :
    Nat.card {u : A →ₗ[ZMod 2] W // finrank (ZMod 2) (range (T + u.comp p)) <
      min (finrank (ZMod 2) V) (finrank (ZMod 2) W)} *
      2 ^ Nat.dist (finrank (ZMod 2) V) (finrank (ZMod 2) W) ≤ Nat.card (A →ₗ[ZMod 2] W) := by
  have hc : Nat.card (ZMod 2) = 2 := by rw [Nat.card_eq_fintype_card, ZMod.card]
  have hbound := conditional_rank_bound (k := ZMod 2) p T h
  rw [hc] at hbound
  exact hbound

end Nilsson
