module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Multiplicative weights for the compact/tail split of the second moment

Section 4 of the second-moment manuscript defines a multiplicative
function ν and uses the largest powerful divisor r of n. The exact
factorization below separates a squarefree summation from a convergent
Euler product. All real powers here are Real.rpow.
-/

@[expose] public section
noncomputable section

namespace Nilsson.Moment
open Finset

/-- Prime-power factors in BSSbound, including the empty power. -/
def localNu (p e : ℕ) : ℝ :=
  (p : ℝ) ^ (match e with
    | 0 => (0 : ℝ)
    | 1 => -6
    | 2 => -12
    | 3 => -17
    | _ => -11 * (e : ℝ) / 2)

/-- The multiplicative weight on positive integers. -/
def nu (n : ℕ) : ℝ := n.factorization.prod localNu

def Powerful (m : ℕ) : Prop := ∀ p : ℕ, m.factorization p ≠ 1

instance (m : ℕ) : Decidable (Powerful m) := Classical.propDecidable _

/-- All prime powers of exponent at least two, with their full exponents. -/
def high (n : ℕ) := n.factorization.filter (fun p => 2 ≤ n.factorization p)
def low (n : ℕ) := n.factorization.filter (fun p => ¬2 ≤ n.factorization p)

def r (n : ℕ) : ℕ := (high n).prod (· ^ ·)
def s (n : ℕ) : ℕ := (low n).prod (· ^ ·)

theorem r_factorization (n : ℕ) : (r n).factorization = high n := by
  apply Nat.factorization_prod_pow_eq_self_of_le_factorization (n := n)
  intro p
  simp only [high, Finsupp.filter_apply]
  split <;> simp

theorem s_factorization (n : ℕ) : (s n).factorization = low n := by
  apply Nat.factorization_prod_pow_eq_self_of_le_factorization (n := n)
  intro p
  simp only [low, Finsupp.filter_apply]
  split <;> simp

theorem r_powerful (n : ℕ) : Powerful (r n) := by
  intro p
  rw [r_factorization, high, Finsupp.filter_apply]
  split <;> omega

theorem decompose {n : ℕ} (hn : n ≠ 0) : r n * s n = n := by
  rw [r, s, high, low, Finsupp.prod_filter_mul_prod_filter_not]
  exact Nat.prod_factorization_pow_eq_self hn

theorem r_pos {n : ℕ} (hn : n ≠ 0) : 0 < r n :=
  Nat.pos_of_ne_zero fun h => hn (by rw [← decompose hn, h, zero_mul])

theorem s_pos {n : ℕ} (hn : n ≠ 0) : 0 < s n :=
  Nat.pos_of_ne_zero fun h => hn (by rw [← decompose hn, h, mul_zero])

/-- r(n) is the largest powerful divisor, even in the divisibility order. -/
theorem greatest_powerful {n d : ℕ} (hn : n ≠ 0) (hd : d ∣ n) (hp : Powerful d) :
    d ∣ r n := by
  have hd' := ne_zero_of_dvd_ne_zero hn hd
  refine (Nat.factorization_le_iff_dvd hd' (r_pos hn).ne').mp ?_
  have h := (Nat.factorization_le_iff_dvd hd' hn).mpr hd
  intro p
  have he := hp p
  have hl := h p
  rw [r_factorization, high, Finsupp.filter_apply]
  split <;> omega

theorem low_prime {n p : ℕ} (hp : p ∈ (s n).primeFactors) :
    (s n).factorization p = 1 := by
  have hne : (s n).factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp
  rw [s_factorization, low, Finsupp.filter_apply] at hne ⊢
  split at hne <;> split <;> omega

theorem nu_nonneg (n : ℕ) : 0 ≤ nu n := by
  unfold nu Finsupp.prod
  exact prod_nonneg fun p _ => Real.rpow_nonneg (Nat.cast_nonneg p) _

theorem nu_decompose (n : ℕ) : nu (r n) * nu (s n) = nu n := by
  rw [nu, nu, r_factorization, s_factorization, high, low,
    Finsupp.prod_filter_mul_prod_filter_not]
  rfl

theorem cast_prod_rpow {ι : Type*} (S : Finset ι) (f : ι → ℕ) (a : ℝ) :
    ((∏ i ∈ S, f i : ℕ) : ℝ)^a = ∏ i ∈ S, (f i : ℝ)^a := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [prod_insert hi, prod_insert hi, Nat.cast_mul, Real.mul_rpow (by positivity)
      (by positivity), ih]

theorem nu_squarefree {n : ℕ} (hn : n ≠ 0) : nu (s n) = (s n : ℝ)^(-6 : ℝ) := by
  calc
    _ = ∏ p ∈ (s n).primeFactors, ((p ^ (s n).factorization p : ℕ) : ℝ)^(-6 : ℝ) := by
      unfold nu Finsupp.prod
      apply prod_congr rfl
      intro p hp
      rw [low_prime hp, pow_one]
      rfl
    _ = _ := by
      rw [← cast_prod_rpow]
      exact congrArg (fun m : ℕ => (m : ℝ)^(-6 : ℝ))
        (Nat.prod_factorization_pow_eq_self (s_pos hn).ne')

/-- The nonnegative powerful-part factor whose series is summable. -/
def coeff (m : ℕ) := (m : ℝ)^(51/10 : ℝ) * nu m

def weight (n : ℕ) := (n : ℝ)^(21/4 : ℝ) * nu n * (r n : ℝ)^(1/10 : ℝ)

theorem weight_factor {n : ℕ} (hn : n ≠ 0) :
    weight n = coeff (r n) * (r n : ℝ)^(1/4 : ℝ) * (s n : ℝ)^(-3/4 : ℝ) := by
  have hr : 0 < (r n : ℝ) := by exact_mod_cast r_pos hn
  have hs : 0 < (s n : ℝ) := by exact_mod_cast s_pos hn
  have h : (n : ℝ) = r n * (s n : ℝ) := by exact_mod_cast (decompose hn).symm
  rw [weight, coeff, h, Real.mul_rpow hr.le hs.le, ← nu_decompose n, nu_squarefree hn]
  rw [show (-3/4 : ℝ) = 21/4 + (-6) by ring, Real.rpow_add hs]
  have he : (r n : ℝ)^(21/4 : ℝ) * (r n : ℝ)^(1/10 : ℝ) =
      (r n : ℝ)^(51/10 : ℝ) * (r n : ℝ)^(1/4 : ℝ) := by
    rw [← Real.rpow_add hr, ← Real.rpow_add hr]
    congr 1
    ring
  calc
    _ = ((r n : ℝ)^(21/4 : ℝ) * (r n : ℝ)^(1/10 : ℝ)) * nu (r n) *
        ((s n : ℝ)^(21/4 : ℝ) * (s n : ℝ)^(-6 : ℝ)) := by ring
    _ = _ := by rw [he]; ring

end Nilsson.Moment
end

