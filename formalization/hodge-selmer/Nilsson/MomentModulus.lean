module

public import Nilsson.MomentScale
public import Mathlib.Data.Nat.Squarefree
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The squarefree modulus retained in the regular range

For n = |a|, q is the product of primes above 3 dividing n exactly once.
Outside the exceptional regions, q is large and contains every prime
divisor larger than both 3 and the allowed powerful part.
-/

@[expose] public section
noncomputable section

namespace Nilsson.Moment
open Finset

def primes (n : ℕ) := (s n).primeFactors.filter fun p => 3 < p

def q (n : ℕ) := ∏ p ∈ primes n, p

theorem mem_primes {p n : ℕ} : p ∈ primes n ↔ 3 < p ∧ n.factorization p = 1 := by
  rw [primes, mem_filter]
  constructor
  · intro h
    have H := low_prime h.1
    rw [s_factorization, low, Finsupp.filter_apply] at H
    exact ⟨h.2, by split at H <;> omega⟩
  rintro ⟨hp,h⟩
  refine ⟨?_,hp⟩
  rw [← Nat.support_factorization, Finsupp.mem_support_iff]
  simp [s_factorization, low, h]

theorem squarefree_s {n : ℕ} (hn : 0 < n) : Squarefree (s n) := by
  refine Nat.squarefree_of_factorization_le_one (s_pos hn.ne').ne' ?_
  intro p
  rw [s_factorization, low, Finsupp.filter_apply]
  split <;> omega

theorem small_factor {n : ℕ} (hn : 0 < n) :
    ∃ k : ℕ, k ≤ 6 ∧ q n * k = s n := by
  let T := (s n).primeFactors.filter fun p => ¬3 < p
  refine ⟨∏ p ∈ T, p, ?_, ?_⟩
  · have hs : T ⊆ {2,3} := by
      intro p hp
      obtain ⟨hp,hu⟩ := mem_filter.mp hp
      have hl := (Nat.mem_primeFactors.mp hp).1.two_le
      simp only [mem_insert, mem_singleton]
      omega
    calc
      _ ≤ ∏ p ∈ ({2,3} : Finset ℕ), p := prod_le_prod_of_subset_of_one_le₀ hs
        (fun _ _ => Nat.zero_le _) (by
          intro p hp _
          simp only [mem_insert, mem_singleton] at hp
          omega)
      _ = 6 := by norm_num
  · unfold q primes T
    rw [prod_filter_mul_prod_filter_not, Nat.prod_primeFactors_of_squarefree (squarefree_s hn)]

theorem squarefree_q {n : ℕ} (hn : 0 < n) : Squarefree (q n) := by
  obtain ⟨k,_,he⟩ := small_factor hn
  have hd : q n ∣ s n := ⟨k,he.symm⟩
  exact fun x h => squarefree_s hn x (dvd_trans h hd)

theorem large_prime_dvd {p n : ℕ} (hn : 0 < n) (hp : p.Prime) (hd : p ∣ n)
    (hp3 : 3 < p) (hpr : r n < p) : p ∣ q n := by
  apply dvd_prod_of_mem (fun p : ℕ => p)
  apply mem_primes.mpr
  have he := hp.factorization_pos_of_dvd hn.ne' hd
  refine ⟨hp3, ?_⟩
  by_contra h
  have hf : 1 ≤ (r n).factorization p := by
    rw [r_factorization, high, Finsupp.filter_apply]
    split <;> omega
  have hd' := (hp.dvd_iff_one_le_factorization (r_pos hn.ne').ne').mpr hf
  exact hpr.not_ge (Nat.le_of_dvd (r_pos hn.ne') hd')


theorem n_le {n : ℕ} (hn : 0 < n) : n ≤ r n * (6 * q n) := by
  obtain ⟨k,hk,he⟩ := small_factor hn
  calc
    _ = r n * s n := (decompose hn.ne').symm
    _ = r n * (k * q n) := by rw [mul_comm k,he]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hk)

/-- All modulus and scale requirements after the exceptional set is removed. -/
structure Regular (X η t : ℝ) (n : ℕ) : Prop where
  scale : t ≤ X^η
  coeff : X^(1-η) ≤ (n : ℝ)
  powerful : (r n : ℝ) ≤ X^η
  squarefree : Squarefree (q n)
  modulus : X^(1-2*η) ≤ 6*(q n : ℝ)
  capture : ∀ p : ℕ, p.Prime → p ∣ n → 3 < p → X^η < (p : ℝ) → p ∣ q n

theorem regular_of_not_exceptional {X η t : ℝ} (hX : 0 < X) {n : ℕ} (hn : 0 < n)
    (h : ¬ Exceptional X (X^η) t n) : Regular X η t n := by
  have ht := le_of_not_ge (fun ht => h (Or.inl ht))
  have hl := le_of_not_ge (fun hl => h (Or.inr (Or.inl hl)))
  have hr := le_of_not_ge (fun hr => h (Or.inr (Or.inr hr)))
  have hd : 0 < X^η := by positivity
  have hn' : X^(1-η) ≤ (n : ℝ) := by
    rw [Real.rpow_sub hX, Real.rpow_one, div_le_iff₀ hd]
    exact hl
  refine ⟨ht,hn',hr,squarefree_q hn,?_,?_⟩
  · rw [show 1-2*η = 1-η-η by ring, Real.rpow_sub hX, div_le_iff₀ hd, mul_comm]
    have hu : (n : ℝ) ≤ (r n : ℝ) * (6 * (q n : ℝ)) := by exact_mod_cast n_le hn
    exact (hn'.trans hu).trans (mul_le_mul_of_nonneg_right hr (by positivity))
  · intro p hp hpn h3 hpx
    apply large_prime_dvd hn hp hpn h3
    exact_mod_cast hr.trans_lt hpx

end Nilsson.Moment
end
