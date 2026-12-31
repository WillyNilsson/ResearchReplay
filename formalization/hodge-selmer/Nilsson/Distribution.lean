module

public import Nilsson.Twists
public import Nilsson.Exact
public import Mathlib.Algebra.Order.Field.Rat

/-! Exact conditional count and the normalized failure bound. -/

public section
namespace Nilsson
open LinearMap Module

variable {k V A W : Type*} [Field k] [Finite k]
  [AddCommGroup V] [Module k V] [Finite V] [AddCommGroup A] [Module k A] [Finite A]
  [AddCommGroup W] [Module k W] [Finite W]
  (p : V →ₗ[k] A) (T : V →ₗ[k] W)

theorem noise_kernel_card :
    Nat.card (ker (noise p T)) = Nat.card k ^
      (finrank k A * finrank k W - finrank k (V ⧸ ker p) * finrank k (W ⧸ forced p T)) := by
  let : Finite (V ⧸ ker p) := Finite.of_surjective _ (ker p).mkQ_surjective
  let : Finite (W ⧸ forced p T) := Finite.of_surjective _ (forced p T).mkQ_surjective
  have hc := all_card p T
  rw [uniform_map_count, uniform_map_count] at hc
  have he : finrank k (V ⧸ ker p) * finrank k (W ⧸ forced p T) ≤
      finrank k A * finrank k W := by
    apply Nat.mul_le_mul
    · exact finrank_le_finrank_of_injective (ker_eq_bot.mp
        ((ker p).ker_liftQ_eq_bot' p rfl))
    · have h := (forced p T).finrank_quotient_add_finrank
      omega
  apply Nat.eq_of_mul_eq_mul_left
    (show 0 < Nat.card k ^ (finrank k (V ⧸ ker p) * finrank k (W ⧸ forced p T)) from
      pow_pos Nat.card_pos _)
  rw [← hc, ← pow_add, Nat.add_sub_of_le he]

/-- Count maximal-rank perturbations. The product counts full-rank quotient maps,
and the final power counts the independent choices in each fiber. -/
theorem conditional_rank_exact (h : Set.InjOn T (ker p : Set V)) :
    let m := finrank k (V ⧸ ker p)
    let n := finrank k (W ⧸ forced p T)
    Nat.card {u : A →ₗ[k] W // finrank k (range (T + u.comp p)) =
      min (finrank k V) (finrank k W)} =
      (∏ i : Fin (min m n), (Nat.card k ^ max m n - Nat.card k ^ i.val)) *
        Nat.card k ^ (finrank k A * finrank k W - m * n) := by
  let : Finite (V ⧸ ker p) := Finite.of_surjective _ (ker p).mkQ_surjective
  let : Finite (W ⧸ forced p T) := Finite.of_surjective _ (forced p T).mkQ_surjective
  dsimp only
  rw [← uniform_rank_exact k (V ⧸ ker p) (W ⧸ forced p T), ← noise_kernel_card,
      conditional_rank_law p T h (· = min (finrank k V) (finrank k W))]
  congr 1
  apply Nat.card_congr
  refine Equiv.subtypeEquivRight fun f => ?_
  have he := (forcedEquiv p T h).finrank_eq
  have hp := (ker p).finrank_quotient_add_finrank
  have ht := (forced p T).finrank_quotient_add_finrank
  omega

theorem conditional_failure_probability (h : Set.InjOn T (ker p : Set V)) :
    (Nat.card {u : A →ₗ[k] W // finrank k (range (T + u.comp p)) <
      min (finrank k V) (finrank k W)} : ℚ) / Nat.card (A →ₗ[k] W) ≤
      1 / (Nat.card k : ℚ) ^ Nat.dist (finrank k V) (finrank k W) := by
  have hc : 0 < Nat.card (A →ₗ[k] W) := by
    rw [uniform_map_count]
    exact pow_pos Nat.card_pos _
  have hq : (0 : ℚ) < Nat.card k := by exact_mod_cast (Nat.card_pos (α := k))
  rw [div_le_div_iff₀ (by exact_mod_cast hc) (pow_pos hq _), one_mul]
  exact_mod_cast conditional_rank_bound p T h

end Nilsson
