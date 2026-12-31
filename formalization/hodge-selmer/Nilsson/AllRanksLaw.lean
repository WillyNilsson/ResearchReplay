module

public import Nilsson.AllRanksMoments
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Normalization and moments of the exact shifted law

The weighting by the number of ordered independent d-tuples in the
kernel gives every frame moment. The same probabilities apply at any
forced rank offset.
-/

@[expose] public section
noncomputable section

namespace Nilsson.AllRanks
open LinearMap Module Finset
open scoped Classical

variable (k V W : Type*) [Field k] [Finite k]
  [AddCommGroup V] [Module k V] [Finite V] [AddCommGroup W] [Module k W] [Finite W]

theorem sum_by_rank [Fintype (V →ₗ[k] W)] (w : ℕ → ℕ) :
    (∑ f : V →ₗ[k] W, w (finrank k (ker f))) =
      ∑ r ∈ Finset.range (min (finrank k V) (finrank k W) + 1),
        count (Nat.card k) (finrank k V) (finrank k W) r * w (finrank k V - r) := by
  let rk (f : V →ₗ[k] W) := finrank k (LinearMap.range f)
  have hr (f : V →ₗ[k] W) (_ : f ∈ univ) :
      rk f ∈ Finset.range (min (finrank k V) (finrank k W) + 1) :=
    mem_range.mpr (Nat.lt_succ_iff.mpr (le_min f.finrank_range_le (LinearMap.range f).finrank_le))
  rw [← sum_fiberwise_of_maps_to hr]
  apply sum_congr rfl
  intro r _
  have he (f : V →ₗ[k] W) (hf : f ∈ univ.filter (fun f => rk f = r)) :
      w (finrank k (ker f)) = w (finrank k V - r) := by
    have hh : finrank k (LinearMap.range f) = r := (mem_filter.mp hf).2
    have hk := f.finrank_range_add_finrank_ker
    congr 1
    omega
  rw [sum_congr rfl he, sum_const, smul_eq_mul,← rank_count k V W r,
    Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Every independent-tuple moment as a weighted sum of exact rank counts. -/
theorem rank_moment (d : ℕ) :
    let q := Nat.card k
    let m := finrank k V
    let n := finrank k W
    (∑ r ∈ Finset.range (min m n + 1), count q m n r * ways q (m-r) d) *
      q^(d*n) = q^(m*n) * ways q m d := by
  let := finite_maps k V W
  let := Fintype.ofFinite (V →ₗ[k] W)
  have H := frame_moment k V W d
  rw [sum_by_rank k V W (fun s => ways (Nat.card k) s d),uniform_map_count] at H
  exact H

theorem normalized (m n : ℕ) :
    (∑ r ∈ Finset.range (min m n + 1), count (Nat.card k) m n r) =
      Nat.card k ^ (m*n) := by
  simpa [ways] using rank_moment k (Fin m → k) (Fin n → k) 0

theorem probability_sum (m n off : ℕ) :
    (∑ r ∈ Finset.range (min m n + 1), probability (Nat.card k) m n off (r+off)) = 1 := by
  simp only [probability,shifted,Nat.le_add_left,ite_true,Nat.add_sub_cancel]
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul,← div_eq_mul_inv,← Nat.cast_sum,normalized,Nat.cast_pow,
    div_self (pow_ne_zero _ (by exact_mod_cast (Nat.card_pos (α := k)).ne'))]

end Nilsson.AllRanks
end
