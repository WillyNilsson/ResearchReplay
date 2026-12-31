module

public import Nilsson.HodgeSpan

/-!
# Lifting the quotient calculation of Proposition `span`

Two binomial computations for traces. Unlike the computation on a
homologically primitive vector, the power a^(k+1) x only has to vanish
against the indicated tests.
-/

@[expose] public section
noncomputable section
namespace Nilsson.Hodge

open Finset

variable {S K : Type*} [CommRing S] [Field K]
    (tr : S →+ K) (a z x y : S) (k l : ℕ)

theorem power_top_modulo (hz : z^(l+1) = 0)
    (hy : ∀ u v : ℕ, tr (y * a^u * z^v * (a^(k+1) * x)) = 0) :
    tr (y * ((a+z)^(k+l)*x)) =
      (k+l).choose k • tr (y * (z^l * (a^k*x))) := by
  rw [add_pow, sum_mul, mul_sum, map_sum, sum_eq_single_of_mem k (mem_range.mpr (by omega))]
  · rw [Nat.add_sub_cancel_left, ← map_nsmul, nsmul_eq_mul]
    congr 1
    ring
  intro j hj hjk
  rcases lt_or_gt_of_ne hjk with h | h
  · have hzero := pow_eq_zero_of_le (show l+1 ≤ k+l-j by omega) hz
    rw [hzero]
    simp
  · let c := (k+l).choose j
    have he : a^j = a^(j-(k+1)) * a^(k+1) := by
      rw [← pow_add, Nat.sub_add_cancel h]
    rw [he]
    convert congrArg (fun t => c • t) (hy (j-(k+1)) (k+l-j)) using 1
    · rw [← map_nsmul, nsmul_eq_mul]
      unfold c
      congr 1
      ring
    · rw [smul_zero]

theorem delta_top_modulo
    (hy : ∀ u v : ℕ, tr (y * a^u * z^v * (a^(k+1) * x)) = 0) :
    tr (y * (delta a z l * (a^k*x))) = tr (y * (z^l * (a^k*x))) := by
  rw [delta, sum_mul, mul_sum, map_sum, sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
  · rw [pow_zero, one_mul, Nat.sub_zero]
  intro j _ hj
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
  rw [show y * ((-a)^(j+1) * z^(l-(j+1)) * (a^k*x)) =
    (-1:S)^(j+1) * (y * a^j * z^(l-(j+1)) * (a^(k+1) * x)) by
      rw [neg_pow]
      ring]
  rcases (neg_one_pow_eq_or S (j+1)) with h | h
  · rw [h, one_mul, hy]
  · rw [h, neg_one_mul, map_neg, hy, neg_zero]

theorem trace_identity_modulo (hz : z^(l+1) = 0)
    (hy : ∀ u v : ℕ, tr (y * a^u * z^v * (a^(k+1) * x)) = 0)
    (he : (a+z)^(k+l) * y = delta a z l * (a^k*x)) :
    tr (x * (delta a z l * (a^k*x))) =
      (k+l).choose k • tr (y * ((a+z)^(k+l)*y)) := by
  calc
    _ = tr (y * ((a+z)^(k+l)*x)) := by rw [← he]; congr 1; ring
    _ = _ := by
      rw [power_top_modulo tr a z x y k l hz hy, he, delta_top_modulo tr a z x y k l hy]

end Nilsson.Hodge

#print axioms Nilsson.Hodge.trace_identity_modulo
