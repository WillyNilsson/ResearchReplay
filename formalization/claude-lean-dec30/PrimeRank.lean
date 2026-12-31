import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# PrimeRank: the cancellation threshold

Formalization of the last step of Section 7 of the manuscript.

Excess slots are indexed by residues `r ∈ {1, …, p-1}` (that is, `Finset.Ico 1 p`).
They come in groups of `n = p - 2` equal labels. The hypotheses are:

* opposite labels `r` and `p - r` never both have positive excess;
* the total count is at most `2n + 1`;
* the residue-weighted sum is `≡ 0 (mod p)`.

Under these hypotheses all excess counts vanish.
Only `p` odd with `p ≥ 5` is used; primality is not needed.
-/

namespace PrimeRank

/-- For odd `p`, `p ∣ 2x → p ∣ x`. -/
lemma dvd_of_dvd_two_mul {p x : ℕ} (hodd : p % 2 = 1) (h : p ∣ 2 * x) : p ∣ x := by
  obtain ⟨k, hk⟩ : ∃ k, 2 * k = p + 1 := ⟨(p + 1) / 2, by omega⟩
  have e : p * x + x = k * (2 * x) := by
    rw [← mul_assoc, mul_comm k 2, hk]; ring
  have h2 : p ∣ p * x + x := by rw [e]; exact h.mul_left k
  exact (Nat.dvd_add_right (dvd_mul_right p x)).mp h2

/-- For odd `p ≥ 2`, `n = p - 2` is invertible mod `p`: `p ∣ (p-2) W → p ∣ W`. -/
lemma dvd_of_dvd_sub_two_mul {p W : ℕ} (hp : 2 ≤ p) (hodd : p % 2 = 1)
    (h1 : p ∣ (p - 2) * W) : p ∣ W := by
  have e : p * W = (p - 2) * W + 2 * W := by
    rw [← add_mul]; congr 1; omega
  have h2 : p ∣ (p - 2) * W + 2 * W := by rw [← e]; exact dvd_mul_right p W
  exact dvd_of_dvd_two_mul hodd ((Nat.dvd_add_right h1).mp h2)

lemma not_dvd_of_lt {p r : ℕ} (h1 : 1 ≤ r) (h2 : r < p) : ¬ p ∣ r := fun h => by
  have := Nat.le_of_dvd (by omega) h
  omega

/-- Balanced count bound: `2u ≤ 2n+1 → u ≤ n`. -/
theorem balanced_bound (n u : ℕ) (h : 2 * u ≤ 2 * n + 1) : u ≤ n := by
  omega

-- Scope: the cancellation threshold for arbitrary odd p ≥ 5 (in particular all
-- primes p ≥ 5).  The excess counts a r (r = 1..p-1) satisfy: they are multiples
-- of n = p-2, no opposite pair r, p-r is simultaneously positive, the total is
-- ≤ 2n+1, and the residue-weighted sum is ≡ 0 mod p.  Conclusion: all a r = 0.
theorem excess_vanish (p : ℕ) (hp : 5 ≤ p) (hodd : p % 2 = 1) (a : ℕ → ℕ)
    (hopp : ∀ r ∈ Finset.Ico 1 p, 0 < a r → a (p - r) = 0)
    (hmul : ∀ r ∈ Finset.Ico 1 p, (p - 2) ∣ a r)
    (hsum : ∑ r ∈ Finset.Ico 1 p, a r ≤ 2 * (p - 2) + 1)
    (hw : p ∣ ∑ r ∈ Finset.Ico 1 p, r * a r) :
    ∀ r ∈ Finset.Ico 1 p, a r = 0 := by
  set S := Finset.Ico 1 p with hS
  obtain ⟨b, hab⟩ : ∃ b : ℕ → ℕ, ∀ r ∈ S, a r = (p - 2) * b r :=
    ⟨fun r => a r / (p - 2), fun r hr => (Nat.mul_div_cancel' (hmul r hr)).symm⟩
  have hsa : ∑ r ∈ S, a r = (p - 2) * ∑ r ∈ S, b r := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl hab
  have hwa : ∑ r ∈ S, r * a r = (p - 2) * ∑ r ∈ S, r * b r := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl ?_
    intro r hr; rw [hab r hr]; ring
  -- at most two blocks of size n
  have hB : ∑ r ∈ S, b r ≤ 2 := by
    have h1 : (p - 2) * ∑ r ∈ S, b r < (p - 2) * 3 := by
      rw [← hsa]; omega
    have := lt_of_mul_lt_mul_left h1 (Nat.zero_le _)
    omega
  -- factor out n = p - 2
  have hW : p ∣ ∑ r ∈ S, r * b r := by
    have h1 : p ∣ (p - 2) * ∑ r ∈ S, r * b r := by rw [← hwa]; exact hw
    exact dvd_of_dvd_sub_two_mul (by omega) hodd h1
  intro r hr
  by_contra hne
  have hbr : b r ≠ 0 := by
    intro h0; apply hne; rw [hab r hr, h0, mul_zero]
  have hsplit : b r + ∑ x ∈ S.erase r, b x = ∑ x ∈ S, b x :=
    Finset.add_sum_erase S b hr
  have hwsplit : r * b r + ∑ x ∈ S.erase r, x * b x = ∑ x ∈ S, x * b x :=
    Finset.add_sum_erase S (fun x => x * b x) hr
  have hr1 : 1 ≤ r := (Finset.mem_Ico.mp hr).1
  have hr2 : r < p := (Finset.mem_Ico.mp hr).2
  by_cases hR : ∑ x ∈ S.erase r, b x = 0
  · -- a single label carries one or two blocks
    have hz := Finset.sum_eq_zero_iff.mp hR
    have hw0 : ∑ x ∈ S.erase r, x * b x = 0 :=
      Finset.sum_eq_zero (fun x hx => by rw [hz x hx, mul_zero])
    rw [hw0, add_zero] at hwsplit
    rw [← hwsplit] at hW
    have hbr2 : b r = 1 ∨ b r = 2 := by omega
    rcases hbr2 with h | h
    · rw [h, mul_one] at hW
      exact not_dvd_of_lt hr1 hr2 hW
    · rw [h, mul_comm] at hW
      exact not_dvd_of_lt hr1 hr2 (dvd_of_dvd_two_mul hodd hW)
  · -- two distinct labels with one block each
    obtain ⟨s, hs, hbs⟩ : ∃ s ∈ S.erase r, b s ≠ 0 := by
      by_contra hall
      push_neg at hall
      exact hR (Finset.sum_eq_zero hall)
    have hsplit2 : b s + ∑ x ∈ (S.erase r).erase s, b x = ∑ x ∈ S.erase r, b x :=
      Finset.add_sum_erase _ b hs
    have hwsplit2 : s * b s + ∑ x ∈ (S.erase r).erase s, x * b x
        = ∑ x ∈ S.erase r, x * b x :=
      Finset.add_sum_erase _ (fun x => x * b x) hs
    have hR' : ∑ x ∈ (S.erase r).erase s, b x = 0 := by omega
    have hbr1 : b r = 1 := by omega
    have hbs1 : b s = 1 := by omega
    have hz := Finset.sum_eq_zero_iff.mp hR'
    have hw0 : ∑ x ∈ (S.erase r).erase s, x * b x = 0 :=
      Finset.sum_eq_zero (fun x hx => by rw [hz x hx, mul_zero])
    have hsum2 : ∑ x ∈ S, x * b x = r + s := by
      rw [← hwsplit, ← hwsplit2, hw0, hbr1, hbs1]; ring
    rw [hsum2] at hW
    have hsS : s ∈ S := Finset.mem_of_mem_erase hs
    have hs1 : 1 ≤ s := (Finset.mem_Ico.mp hsS).1
    have hs2 : s < p := (Finset.mem_Ico.mp hsS).2
    have hrs : r + s = p := by
      by_contra hne'
      rcases Nat.lt_or_ge (r + s) p with hlt | hge
      · exact not_dvd_of_lt (by omega) hlt hW
      · obtain ⟨t, ht⟩ : ∃ t, r + s = p + t := ⟨r + s - p, by omega⟩
        rw [ht] at hW
        have := (Nat.dvd_add_right (dvd_refl p)).mp hW
        exact not_dvd_of_lt (by omega) (by omega) this
    have hpos : 0 < a r := Nat.pos_of_ne_zero hne
    have has : a s = 0 := by
      have := hopp r hr hpos
      rwa [show p - r = s by omega] at this
    rw [hab s hsS, hbs1, mul_one] at has
    omega

end PrimeRank

#print axioms PrimeRank.balanced_bound
#print axioms PrimeRank.excess_vanish
