import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace SchreierAffinity

open Finset

/-- Affinity bound: for nonnegative arrays with self pairings at least `1/2`,
the affinity of `P = g u / g(u)` and `Q = h v / h(v)` is at most `2 √(g(v) h(u))`. -/
theorem affinity_bound {ι : Type*} (s : Finset ι) (u g v h P Q : ι → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hg : ∀ i, 0 ≤ g i) (hv : ∀ i, 0 ≤ v i) (hh : ∀ i, 0 ≤ h i)
    (hA : 1 / 2 ≤ ∑ i ∈ s, g i * u i) (hB : 1 / 2 ≤ ∑ i ∈ s, h i * v i)
    (hP : ∀ z, P z = g z * u z / ∑ i ∈ s, g i * u i)
    (hQ : ∀ z, Q z = h z * v z / ∑ i ∈ s, h i * v i) :
    ∑ z ∈ s, Real.sqrt (P z * Q z)
      ≤ 2 * Real.sqrt ((∑ i ∈ s, g i * v i) * ∑ i ∈ s, h i * u i) := by
  set A := ∑ i ∈ s, g i * u i with hAdef
  set B := ∑ i ∈ s, h i * v i with hBdef
  have hAB : 1 / 4 ≤ A * B := by nlinarith
  have hr : 1 / 2 ≤ Real.sqrt (A * B) := by
    have := Real.abs_le_sqrt (x := 1 / 2) (y := A * B) (by nlinarith [hAB])
    rwa [abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)] at this
  have hc : 0 ≤ (Real.sqrt (A * B))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hcr : (Real.sqrt (A * B))⁻¹ * Real.sqrt (A * B) = 1 :=
    inv_mul_cancel₀ (ne_of_gt (by linarith))
  have term : ∀ z ∈ s, Real.sqrt (P z * Q z)
      = Real.sqrt (g z * v z) * Real.sqrt (h z * u z) * (Real.sqrt (A * B))⁻¹ := by
    intro z _
    have e : P z * Q z = (g z * v z) * (h z * u z) * (A * B)⁻¹ := by
      rw [hP z, hQ z]; ring
    rw [e, Real.sqrt_mul (mul_nonneg (mul_nonneg (hg z) (hv z)) (mul_nonneg (hh z) (hu z))),
      Real.sqrt_mul (mul_nonneg (hg z) (hv z)), Real.sqrt_inv]
  rw [Finset.sum_congr rfl term, ← Finset.sum_mul]
  have hS0 : 0 ≤ ∑ i ∈ s, Real.sqrt (g i * v i) * Real.sqrt (h i * u i) :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hcs : (∑ i ∈ s, Real.sqrt (g i * v i) * Real.sqrt (h i * u i)) ^ 2
      ≤ (∑ i ∈ s, Real.sqrt (g i * v i) ^ 2) * ∑ i ∈ s, Real.sqrt (h i * u i) ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq s _ _
  have e1 : ∑ i ∈ s, Real.sqrt (g i * v i) ^ 2 = ∑ i ∈ s, g i * v i :=
    Finset.sum_congr rfl (fun i _ => Real.sq_sqrt (mul_nonneg (hg i) (hv i)))
  have e2 : ∑ i ∈ s, Real.sqrt (h i * u i) ^ 2 = ∑ i ∈ s, h i * u i :=
    Finset.sum_congr rfl (fun i _ => Real.sq_sqrt (mul_nonneg (hh i) (hu i)))
  rw [e1, e2] at hcs
  have hSle := le_trans (le_abs_self _) (Real.abs_le_sqrt hcs)
  set S := ∑ i ∈ s, Real.sqrt (g i * v i) * Real.sqrt (h i * u i)
  have hSc : S * (Real.sqrt (A * B))⁻¹ * Real.sqrt (A * B) = S := by
    rw [mul_assoc, hcr, mul_one]
  nlinarith [mul_nonneg (mul_nonneg hS0 hc) (by linarith : 0 ≤ 2 * Real.sqrt (A * B) - 1)]

/-- Sum of pointwise minima of `L1`-approximations is at most `3δ`. -/
theorem min_mass_bound {ι : Type*} (s : Finset ι) (P Q P' Q' : ι → ℝ) (δ : ℝ)
    (hP : ∀ z, 0 ≤ P z) (hQ : ∀ z, 0 ≤ Q z)
    (h1 : ∑ z ∈ s, |P' z - P z| ≤ δ) (h2 : ∑ z ∈ s, |Q' z - Q z| ≤ δ)
    (haff : ∑ z ∈ s, Real.sqrt (P z * Q z) ≤ δ) :
    ∑ z ∈ s, min (P' z) (Q' z) ≤ 3 * δ := by
  have key : ∀ z, min (P' z) (Q' z)
      ≤ Real.sqrt (P z * Q z) + |P' z - P z| + |Q' z - Q z| := by
    intro z
    have a1 := le_abs_self (P' z - P z)
    have a2 := le_abs_self (Q' z - Q z)
    have b1 := abs_nonneg (P' z - P z)
    have b2 := abs_nonneg (Q' z - Q z)
    rcases le_total (P z) (Q z) with hle | hle
    · have hm : P z ≤ Real.sqrt (P z * Q z) :=
        calc P z = Real.sqrt (P z * P z) := (Real.sqrt_mul_self (hP z)).symm
          _ ≤ Real.sqrt (P z * Q z) :=
            Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hle (hP z))
      have := min_le_left (P' z) (Q' z)
      linarith
    · have hm : Q z ≤ Real.sqrt (P z * Q z) :=
        calc Q z = Real.sqrt (Q z * Q z) := (Real.sqrt_mul_self (hQ z)).symm
          _ ≤ Real.sqrt (P z * Q z) :=
            Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hle (hQ z))
      have := min_le_right (P' z) (Q' z)
      linarith
  calc ∑ z ∈ s, min (P' z) (Q' z)
      ≤ ∑ z ∈ s, (Real.sqrt (P z * Q z) + |P' z - P z| + |Q' z - Q z|) :=
        Finset.sum_le_sum (fun z _ => key z)
    _ = ∑ z ∈ s, Real.sqrt (P z * Q z) + ∑ z ∈ s, |P' z - P z|
          + ∑ z ∈ s, |Q' z - Q z| := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ ≤ 3 * δ := by linarith

/-- Restricted masses on the comparison set `{P' ≤ Q'}` and its complement are
bounded by the sum of pointwise minima. -/
theorem restricted_mass {ι : Type*} (s : Finset ι) (P' Q' : ι → ℝ)
    (hP' : ∀ z, 0 ≤ P' z) (hQ' : ∀ z, 0 ≤ Q' z) :
    ∑ z ∈ s.filter (fun z => P' z ≤ Q' z), P' z ≤ ∑ z ∈ s, min (P' z) (Q' z) ∧
    ∑ z ∈ s.filter (fun z => ¬ P' z ≤ Q' z), Q' z ≤ ∑ z ∈ s, min (P' z) (Q' z) := by
  rw [Finset.sum_filter, Finset.sum_filter]
  constructor
  · apply Finset.sum_le_sum
    intro z _
    by_cases hz : P' z ≤ Q' z
    · rw [if_pos hz, min_eq_left hz]
    · rw [if_neg hz]
      exact le_min (hP' z) (hQ' z)
  · apply Finset.sum_le_sum
    intro z _
    by_cases hz : P' z ≤ Q' z
    · rw [if_neg (not_not.mpr hz)]
      exact le_min (hP' z) (hQ' z)
    · rw [if_pos hz, min_eq_right (le_of_lt (not_le.mp hz))]

/-- Scope: combined statement. Nonnegative finite arrays `u,g,v,h` with self pairings
`≥ 1/2`; `P = gu/g(u)`, `Q = hv/h(v)`. Affinity `≤ 2√(g(v)h(u))`; if moreover the
affinity is `≤ δ` and nonnegative `P',Q'` are within `δ` of `P,Q` in `L1`, then the sum
of minima and both restricted masses on the comparison set are `≤ 3δ`. -/
theorem schreier_separation {ι : Type*} (s : Finset ι) (u g v h P Q P' Q' : ι → ℝ)
    (δ : ℝ)
    (hu : ∀ i, 0 ≤ u i) (hg : ∀ i, 0 ≤ g i) (hv : ∀ i, 0 ≤ v i) (hh : ∀ i, 0 ≤ h i)
    (hA : 1 / 2 ≤ ∑ i ∈ s, g i * u i) (hB : 1 / 2 ≤ ∑ i ∈ s, h i * v i)
    (hP : ∀ z, P z = g z * u z / ∑ i ∈ s, g i * u i)
    (hQ : ∀ z, Q z = h z * v z / ∑ i ∈ s, h i * v i)
    (hP' : ∀ z, 0 ≤ P' z) (hQ' : ∀ z, 0 ≤ Q' z)
    (h1 : ∑ z ∈ s, |P' z - P z| ≤ δ) (h2 : ∑ z ∈ s, |Q' z - Q z| ≤ δ)
    (haff : ∑ z ∈ s, Real.sqrt (P z * Q z) ≤ δ) :
    ∑ z ∈ s, Real.sqrt (P z * Q z)
        ≤ 2 * Real.sqrt ((∑ i ∈ s, g i * v i) * ∑ i ∈ s, h i * u i) ∧
    ∑ z ∈ s, min (P' z) (Q' z) ≤ 3 * δ ∧
    ∑ z ∈ s.filter (fun z => P' z ≤ Q' z), P' z ≤ 3 * δ ∧
    ∑ z ∈ s.filter (fun z => ¬ P' z ≤ Q' z), Q' z ≤ 3 * δ := by
  have hApos : 0 < ∑ i ∈ s, g i * u i := by linarith
  have hBpos : 0 < ∑ i ∈ s, h i * v i := by linarith
  have hPn : ∀ z, 0 ≤ P z := fun z => by
    rw [hP z]; exact div_nonneg (mul_nonneg (hg z) (hu z)) (le_of_lt hApos)
  have hQn : ∀ z, 0 ≤ Q z := fun z => by
    rw [hQ z]; exact div_nonneg (mul_nonneg (hh z) (hv z)) (le_of_lt hBpos)
  have hm := min_mass_bound s P Q P' Q' δ hPn hQn h1 h2 haff
  have hr := restricted_mass s P' Q' hP' hQ'
  exact ⟨affinity_bound s u g v h P Q hu hg hv hh hA hB hP hQ, hm,
    le_trans hr.1 hm, le_trans hr.2 hm⟩

end SchreierAffinity

#print axioms SchreierAffinity.affinity_bound
#print axioms SchreierAffinity.min_mass_bound
#print axioms SchreierAffinity.restricted_mass
#print axioms SchreierAffinity.schreier_separation
