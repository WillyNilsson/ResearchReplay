import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# HalfTraceAtom

Finite-sum core of the "atom estimate" of Section 8 and its truncated
version used in Section 11.  The group geometry (unitary `T`, the trace
`⟨T⟩_x`, eigenvalue decomposition) is kept separate: here a trace is
modelled as a finite average `∑ p i * z i` of complex numbers in the unit
disk with respect to a probability vector `p`, and the atom is an index
`i0` with `z i0 = 1`.  The energy `E = ∑ p i * ‖z i - 1‖²` is the finite
analogue of `E_x(T) = ⟨(T-1)^*(T-1)⟩_x`.
-/

namespace HalfTraceAtom

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The weighted mean `∑ p i * z i`. -/
noncomputable def mean (p : ι → ℝ) (z : ι → ℂ) : ℂ := ∑ i, (p i : ℂ) * z i

/-- The weighted displacement energy `∑ p i * ‖z i - 1‖²`. -/
noncomputable def energy (p : ι → ℝ) (z : ι → ℂ) : ℝ := ∑ i, p i * ‖z i - 1‖ ^ 2

/-- Values with the entries in `S` set to zero. -/
noncomputable def trunc (S : Finset ι) (z : ι → ℂ) : ι → ℂ :=
  fun i => if i ∈ S then 0 else z i

lemma normSq_expand (z : ℂ) : ‖z‖ ^ 2 = z.re * z.re + z.im * z.im := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]

lemma atom_core (m : ℂ) (q : ℝ) (h : ‖m - (q : ℂ)‖ ≤ 1 - q) :
    2 * q * (1 - m.re) ≤ 1 - ‖m‖ ^ 2 := by
  have h0 := norm_nonneg (m - (q : ℂ))
  have hsq := mul_self_le_mul_self h0 h
  have e1 := normSq_expand m
  have e2 := normSq_expand (m - (q : ℂ))
  have hre : (m - (q : ℂ)).re = m.re - q := by simp
  have him : (m - (q : ℂ)).im = m.im := by simp
  rw [hre, him] at e2
  nlinarith [e1, e2, hsq]

lemma pt_energy (w : ℂ) (hw : ‖w‖ ≤ 1) :
    ‖w - 1‖ ^ 2 ≤ 2 * (1 - w.re) ∧ ‖w - 1‖ ^ 2 ≤ 4 ∧ 0 ≤ 1 - w.re := by
  have e1 := normSq_expand w
  have e2 := normSq_expand (w - 1)
  have hre : (w - 1).re = w.re - 1 := by simp
  have him : (w - 1).im = w.im := by simp
  rw [hre, him] at e2
  have hn := norm_nonneg w
  have h1 : ‖w‖ ^ 2 ≤ 1 := by nlinarith [mul_le_mul hw hw hn zero_le_one]
  have htri := norm_sub_le w 1
  rw [norm_one] at htri
  have hn1 := norm_nonneg (w - 1)
  refine ⟨by nlinarith, by nlinarith, ?_⟩
  nlinarith [sq_nonneg w.im, sq_nonneg (w.re - 1)]

lemma mean_sub_atom (p : ι → ℝ) (z : ι → ℂ) (i0 : ι) (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i, p i = 1) (hz : ∀ i, ‖z i‖ ≤ 1) (hz0 : z i0 = 1) :
    ‖mean p z - (p i0 : ℂ)‖ ≤ 1 - p i0 := by
  unfold mean
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0), hz0]
  have hp' : p i0 + ∑ i ∈ Finset.univ.erase i0, p i = 1 := by
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ i0)]; exact hsum
  have e : (p i0 : ℂ) * 1 + ∑ i ∈ Finset.univ.erase i0, (p i : ℂ) * z i - (p i0 : ℂ)
      = ∑ i ∈ Finset.univ.erase i0, (p i : ℂ) * z i := by ring
  rw [e]
  calc ‖∑ i ∈ Finset.univ.erase i0, (p i : ℂ) * z i‖
      ≤ ∑ i ∈ Finset.univ.erase i0, ‖(p i : ℂ) * z i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.univ.erase i0, p i := by
        apply Finset.sum_le_sum
        intro i _
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hp i)]
        calc p i * ‖z i‖ ≤ p i * 1 := mul_le_mul_of_nonneg_left (hz i) (hp i)
          _ = p i := mul_one _
    _ = 1 - p i0 := by linarith

/-- Section 8, atom estimate: `1 - ‖mean‖² ≥ 2 p_{i0} (1 - Re mean)`. -/
theorem atom_ineq (p : ι → ℝ) (z : ι → ℂ) (i0 : ι) (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i, p i = 1) (hz : ∀ i, ‖z i‖ ≤ 1) (hz0 : z i0 = 1) :
    2 * p i0 * (1 - (mean p z).re) ≤ 1 - ‖mean p z‖ ^ 2 :=
  atom_core _ _ (mean_sub_atom p z i0 hp hsum hz hz0)

lemma one_sub_re_mean (p : ι → ℝ) (z : ι → ℂ) (hsum : ∑ i, p i = 1) :
    1 - (mean p z).re = ∑ i, p i * (1 - (z i).re) := by
  unfold mean
  rw [Complex.re_sum]
  simp only [Complex.re_ofReal_mul, mul_sub, mul_one, Finset.sum_sub_distrib, hsum]

lemma energy_le (p : ι → ℝ) (z : ι → ℂ) (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i, p i = 1) (hz : ∀ i, ‖z i‖ ≤ 1) :
    energy p z ≤ 2 * (1 - (mean p z).re) := by
  rw [one_sub_re_mean p z hsum, energy, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have h := mul_le_mul_of_nonneg_left (pt_energy (z i) (hz i)).1 (hp i)
  linarith

lemma sqrt_step (a X c : ℝ) (ha : 0 ≤ a) (h : a ^ 2 ≤ 1 - 2 * c * X) :
    a ≤ Real.exp (-(c * X)) := by
  have h1 := Real.add_one_le_exp (-(2 * c * X))
  have h2 : Real.exp (-(c * X)) * Real.exp (-(c * X)) = Real.exp (-(2 * c * X)) := by
    rw [← Real.exp_add]; congr 1; ring
  have h3 := Real.exp_pos (-(c * X))
  by_contra hc
  push_neg at hc
  nlinarith [mul_pos (sub_pos.2 hc) h3, mul_nonneg (sub_nonneg.2 hc.le) ha]

/-- Section 8, exponential form: `|⟨T⟩| ≤ exp(-c E)` with `c = p_{i0}/2`. -/
theorem atom_exp (p : ι → ℝ) (z : ι → ℂ) (i0 : ι) (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i, p i = 1) (hz : ∀ i, ‖z i‖ ≤ 1) (hz0 : z i0 = 1) :
    ‖mean p z‖ ≤ Real.exp (-(p i0 / 2 * energy p z)) := by
  apply sqrt_step _ _ _ (norm_nonneg _)
  have h1 := atom_ineq p z i0 hp hsum hz hz0
  have h2 := mul_le_mul_of_nonneg_left (energy_le p z hp hsum hz) (hp i0)
  nlinarith

/-- Section 11, truncated atom estimate: entries in `S` set to zero, atom kept. -/
theorem trunc_atom (p : ι → ℝ) (z : ι → ℂ) (i0 : ι) (S : Finset ι) (hS : i0 ∉ S)
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) (hz : ∀ i, ‖z i‖ ≤ 1) (hz0 : z i0 = 1) :
    2 * p i0 * (1 - (mean p (trunc S z)).re) ≤ 1 - ‖mean p (trunc S z)‖ ^ 2 := by
  apply atom_ineq p (trunc S z) i0 hp hsum
  · intro i
    unfold trunc
    split_ifs
    · simp
    · exact hz i
  · simp [trunc, hS, hz0]

/-- Section 11: lost mass plus full displacement (original values) is
controlled by `1 - Re f` for the truncated trace `f`. -/
theorem trunc_displacement (p : ι → ℝ) (z : ι → ℂ) (S : Finset ι)
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) (hz : ∀ i, ‖z i‖ ≤ 1) :
    (∑ i ∈ S, p i) + energy p z ≤ 5 * (1 - (mean p (trunc S z)).re) := by
  have hδ : ∑ i ∈ S, p i = ∑ i, (if i ∈ S then p i else 0) := by
    rw [← Finset.sum_filter]; congr 1; ext i; simp
  rw [hδ, one_sub_re_mean p _ hsum, energy, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  obtain ⟨h1, h2, h3⟩ := pt_energy (z i) (hz i)
  by_cases hi : i ∈ S
  · simp only [trunc, if_pos hi, Complex.zero_re]
    nlinarith [mul_le_mul_of_nonneg_left h2 (hp i), hp i]
  · simp only [trunc, if_neg hi]
    nlinarith [mul_le_mul_of_nonneg_left h1 (hp i), mul_nonneg (hp i) h3]

/-- Section 11, normalized exponent: `|f_U| ≤ exp(-c(δ + E))` with `c = p_{i0}/5`,
where `δ` is the lost mass and `E` the full energy of the original values. -/
theorem trunc_exp (p : ι → ℝ) (z : ι → ℂ) (i0 : ι) (S : Finset ι) (hS : i0 ∉ S)
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) (hz : ∀ i, ‖z i‖ ≤ 1) (hz0 : z i0 = 1) :
    ‖mean p (trunc S z)‖ ≤ Real.exp (-(p i0 / 5 * ((∑ i ∈ S, p i) + energy p z))) := by
  apply sqrt_step _ _ _ (norm_nonneg _)
  have h1 := trunc_atom p z i0 S hS hp hsum hz hz0
  have h2 := mul_le_mul_of_nonneg_left (trunc_displacement p z S hp hsum hz) (hp i0)
  nlinarith

end HalfTraceAtom

-- Scope: finite-sum atom inequality of Section 8.
#print axioms HalfTraceAtom.atom_ineq
-- Scope: exponential form of the Section 8 atom estimate.
#print axioms HalfTraceAtom.atom_exp
-- Scope: truncated atom estimate (Section 11).
#print axioms HalfTraceAtom.trunc_atom
-- Scope: lost mass plus full displacement bound (Section 11).
#print axioms HalfTraceAtom.trunc_displacement
-- Scope: normalized exponent of Section 11.
#print axioms HalfTraceAtom.trunc_exp
