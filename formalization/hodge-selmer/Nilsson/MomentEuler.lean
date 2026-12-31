module

public import Nilsson.MomentWeights
public import Mathlib.Analysis.PSeries
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# An explicit convergent majorant for the powerful-part series

The Euler factors only require p ≥ 2. At exponent j+2 the contribution
is at most p^(-6/5) · 2^(-j/5), covering also the exceptional exponents
2 and 3. This permits an upper bound by the p-series over all integers.
-/

@[expose] public section
noncomputable section

namespace Nilsson.Moment
open Finset

def ratio := (2 : ℝ)^(-1/5 : ℝ)

theorem ratio_nonneg : 0 ≤ ratio := by unfold ratio; positivity

theorem ratio_lt : ratio < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)

/-- A zero coefficient at exponent one excludes non-powerful terms. -/
def factor (p e : ℕ) : ℝ := if e = 1 then 0 else
    ((p^e : ℕ) : ℝ)^(51/10 : ℝ) * localNu p e

theorem factor_nonneg (p e : ℕ) : 0 ≤ factor p e := by
  unfold factor localNu
  split <;> positivity

theorem factor_zero (p : ℕ) : factor p 0 = 1 := by simp [factor, localNu]

theorem factor_one (p : ℕ) : factor p 1 = 0 := by simp [factor]

theorem factor_bound {p : ℕ} (hp : 2 ≤ p) (j : ℕ) :
    factor p (j+2) ≤ (p : ℝ)^(-6/5 : ℝ) * ratio^j := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp1 : (1 : ℝ) ≤ p := by linarith
  have hpos : (0 : ℝ) < p := by linarith
  have hratio : (p : ℝ)^(-1/5 : ℝ) ≤ ratio :=
    Real.rpow_le_rpow_of_nonpos (by norm_num) hp' (by norm_num)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hratio j) (by positivity))
  rw [factor, ite_eq_right (by omega : ¬ j+2 = 1), Nat.cast_pow, ← Real.rpow_natCast_mul hpos.le]
  unfold localNu
  rw [← Real.rpow_add hpos, ← Real.rpow_mul_natCast hpos.le, ← Real.rpow_add hpos]
  apply Real.rpow_le_rpow_of_exponent_le hp1
  match j with
  | 0 => norm_num
  | 1 => norm_num
  | l + 2 =>
    simp only [Nat.cast_add, Nat.cast_ofNat]
    change ((l : ℝ) + 2 + 2) * (51/10) + -11*((l:ℝ)+2+2)/2 ≤ _
    linarith [Nat.cast_nonneg (α := ℝ) l]

/-- Every finite Euler factor has a uniform geometric upper bound. -/
theorem local_sum {p : ℕ} (hp : 2 ≤ p) (N : ℕ) :
    (∑ e ∈ range (N+2), factor p e) ≤ 1 + (p : ℝ)^(-6/5 : ℝ) * (1-ratio)⁻¹ := by
  have hg : (∑ j ∈ range N, ratio^j) ≤ (1-ratio)⁻¹ := by
    rw [← tsum_geometric_of_lt_one ratio_nonneg ratio_lt]
    exact (summable_geometric_of_lt_one ratio_nonneg ratio_lt).sum_le_tsum _
      (fun _ _ => pow_nonneg ratio_nonneg _)
  rw [sum_range_succ', sum_range_succ', factor_zero, factor_one, add_zero, add_comm _ 1]
  apply add_le_add_right
  calc
    _ ≤ ∑ j ∈ range N, (p : ℝ)^(-6/5 : ℝ) * ratio^j :=
      sum_le_sum fun j _ => factor_bound hp j
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hg (by positivity)

/-- The absolute constant used for every cutoff. -/
def eulerBound : ℝ :=
  Real.exp ((∑' n : ℕ, (n : ℝ)^(-6/5 : ℝ)) * (1-ratio)⁻¹)

theorem euler_pos : 0 < eulerBound := Real.exp_pos _

theorem euler_product (P : Finset ℕ) (hP : ∀ p ∈ P, 2 ≤ p) (N : ℕ) :
    (∏ p ∈ P, ∑ e ∈ range (N+2), factor p e) ≤ eulerBound := by
  have hs : Summable (fun n : ℕ => (n : ℝ)^(-6/5 : ℝ)) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  calc
    _ ≤ ∏ p ∈ P, Real.exp ((p : ℝ)^(-6/5 : ℝ) * (1-ratio)⁻¹) := by
      apply prod_le_prod₀
      · exact fun p _ => sum_nonneg fun _ _ => factor_nonneg ..
      intro p hp
      refine (local_sum (hP p hp) N).trans ?_
      rw [add_comm]
      exact Real.add_one_le_exp _
    _ ≤ _ := by
      rw [← Real.exp_sum, ← sum_mul, eulerBound]
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_right
        (hs.sum_le_tsum _ (fun n _ => Real.rpow_nonneg (Nat.cast_nonneg _) _))
        (inv_nonneg.mpr (sub_nonneg.mpr ratio_lt.le))


theorem coeff_nonneg (m : ℕ) : 0 ≤ coeff m :=
  mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (nu_nonneg _)

theorem coeff_factorization {n : ℕ} (hn : n ≠ 0) (hp : Powerful n) :
    coeff n = ∏ p ∈ n.primeFactors, factor p (n.factorization p) := by
  have he : (∏ p ∈ n.primeFactors, p ^ (n.factorization p)) = n :=
    Nat.prod_factorization_pow_eq_self hn
  unfold coeff nu Finsupp.prod
  conv_lhs => lhs; lhs; rw [← he]
  rw [cast_prod_rpow, Nat.support_factorization, ← prod_mul_distrib]
  apply prod_congr rfl
  intro p _
  rw [factor, ite_eq_right (hp p)]

private lemma primes_subset {n N : ℕ} (hn : n ≤ N) : n.primeFactors ⊆ Icc 2 N := by
  intro p hp
  obtain ⟨ht,hd,h₀⟩ := Nat.mem_primeFactors.mp hp
  exact mem_Icc.mpr ⟨ht.two_le, (Nat.le_of_dvd (Nat.pos_of_ne_zero h₀) hd).trans hn⟩

private lemma exp_zero {n p N : ℕ} (hn : n ≤ N) (hp : p ∉ Icc 2 N) :
    n.factorization p = 0 := by
  rw [← Finsupp.notMem_support_iff]
  exact fun h => hp (primes_subset hn h)

def powerfulUpTo (N : ℕ) := (Icc 1 N).filter Powerful

/-- Inject each powerful d ≤ N into its exponent tuple on [2,N].
The enlarged Euler product deliberately includes composite indices,
which have zero exponent on this injection. -/
theorem powerful_sum (N : ℕ) :
    (∑ n ∈ powerfulUpTo N, coeff n) ≤ eulerBound := by
  classical
  let P := Icc 2 N
  let enc : ℕ → ∀ p : ℕ, p ∈ P → ℕ := fun n p _ => n.factorization p
  have h (n : ℕ) (hn : n ∈ powerfulUpTo N) : (1 ≤ n ∧ n ≤ N) ∧ Powerful n :=
    ⟨mem_Icc.mp (mem_filter.mp hn).1, (mem_filter.mp hn).2⟩
  have hinj : Set.InjOn enc (powerfulUpTo N) := by
    intro m hm n hn he
    obtain ⟨⟨hm₀,hmN⟩,_⟩ := h _ hm
    obtain ⟨⟨hn₀,hnN⟩,_⟩ := h _ hn
    apply Nat.eq_of_factorization_eq (by omega) (by omega)
    intro p
    by_cases hp : p ∈ P
    · exact congrFun (congrFun he p) hp
    · rw [exp_zero hmN hp, exp_zero hnN hp]
  refine le_trans ?_ (euler_product P (fun _ hp => (mem_Icc.mp hp).1) N)
  rw [prod_sum]
  apply sum_le_sum_of_injOn enc hinj
  · intro f hf
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hf
    obtain ⟨⟨_,hnN⟩,_⟩ := h _ hn
    apply mem_pi.mpr
    intro p hp
    have h₁ := (mem_Icc.mp hp).1
    have h₂ : n.factorization p ≤ n :=
      (Nat.le_mul_of_pos_left _ (by omega : 0 < p)).trans Nat.mul_factorization_le
    exact mem_range.mpr (by unfold enc; omega)
  · intro n hn
    obtain ⟨⟨hn₀,hnN⟩,hp⟩ := h _ hn
    rw [coeff_factorization (by omega : n ≠ 0) hp]
    change _ ≤ ∏ p ∈ P.attach, factor p.val (n.factorization p.val)
    rw [prod_attach P (fun p => factor p (n.factorization p))]
    refine le_of_eq (prod_subset (primes_subset hnN) ?_)
    intro p _ hnot
    have hz : n.factorization p = 0 := Finsupp.notMem_support_iff.mp hnot
    rw [hz, factor_zero]
  · exact fun _ _ _ => prod_nonneg (fun _ _ => factor_nonneg ..)


/-- Convergence used just after BSSbound, as an actual summability
statement over all positive powerful integers. -/
theorem powerful_series :
    Summable (fun n : ℕ => if Powerful n ∧ n ≠ 0 then coeff n else 0) := by
  apply summable_of_sum_range_le (c := eulerBound)
  · intro n
    split
    · exact coeff_nonneg n
    · exact le_rfl
  intro N
  rw [← sum_filter]
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => coeff_nonneg _))
    (powerful_sum N)
  intro n hn
  obtain ⟨hl, hp, hn⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hn, (mem_range.mp hl).le⟩,hp⟩

end Nilsson.Moment
end

