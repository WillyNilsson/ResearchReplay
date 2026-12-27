import Cube.Slice

/-! The global comparison depends only on the common charge above each cut. -/

namespace Cube.Flux

open Finset Real

variable {M : Type*} [Fintype M] {h D S : M → ℝ} {θ : ℝ}

lemma sweep (ht : Angle θ) (hc : Fintype.card M * θ = π)
    (hs : Ascends h S) (hn : ∃ x y, h x < h y)
    (hd : ∀ s, Upper h s → ∑ z ∈ s, D z = ∑ z ∈ s, S z)
    (s : Finset M) (hu : Upper h s) :
    -(boundary θ (position θ s) (∑ z ∈ s, S z)) ≤
      (∑ z ∈ s, D z ^ 2) - sin θ ^ 2 * ∑ z ∈ s, S z ^ 2 := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h0|h0
    · simp [h0, boundary]
    obtain ⟨g, hg, hf, hcard, hu'⟩ := hu.strip h0 hn
    have hr := ih _ (sdiff_ssubset hf.1 hg) hu'
    have hlen : g.card * θ < π := by
      exact lt_of_lt_of_eq (mul_lt_mul_of_pos_right (by exact_mod_cast hcard) ht.1) hc
    have hstep := pos_step (θ := θ) hf.1
    have hv := pos_le ht (s \ g)
    rw [hstep] at hv
    have hz : position θ s = 0 → ∑ z ∈ s, S z = 0 := by
      intro hz
      rw [pos_start ht hc hz, hs.zero]
    have hp : position θ s + g.card * θ = π → ∑ z ∈ s \ g, S z = 0 := by
      intro hp
      rw [pos_end ht (hstep.trans hp), sum_empty]
    have ha := hs.nonneg hu
    have hb := hs.nonneg hu'
    have hs' : ∑ z ∈ g, S z = (∑ z ∈ s, S z) - ∑ z ∈ s \ g, S z := by
      rw [sum_sdiff_eq_sub hf.1]; ring
    have hd' : ∑ z ∈ g, D z = (∑ z ∈ s, S z) - ∑ z ∈ s \ g, S z := by
      rw [← hd _ hu, ← hd _ hu', sum_sdiff_eq_sub hf.1]; ring
    have he := step ht hg hlen ha hb (pos_nonneg ht hc s) hv hz hp hd' hs' (hs.on_first hu hf)
    rw [← hstep] at he
    have e₁ := sum_sdiff (f := fun z => D z ^ 2) hf.1
    have e₂ := congrArg (fun x => sin θ ^ 2 * x) (sum_sdiff (f := fun z => S z ^ 2) hf.1)
    linarith

/-- Two charges have the same projection to the line. If one admits a plan
moving strictly upwards, the other cannot have arbitrarily small Euclidean norm. -/
theorem compare (ht : Angle θ) (hc : Fintype.card M * θ = π)
    (hs : Ascends h S)
    (hd : ∀ s, Upper h s → ∑ z ∈ s, D z = ∑ z ∈ s, S z) :
    sin θ ^ 2 * (∑ z, S z ^ 2) ≤ ∑ z, D z ^ 2 := by
  by_cases hn : ∃ x, S x ≠ 0
  · have H := sweep ht hc hs (hs.nonconstant hn) hd univ (by simp [Upper])
    rw [hs.zero] at H
    simpa [boundary, sub_nonneg] using H
  push Not at hn
  simp only [hn, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, sum_const_zero, mul_zero]
  exact sum_nonneg fun z _ => sq_nonneg _

end Cube.Flux
