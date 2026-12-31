import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Module MQWeights: the label overlap estimate of Lemma `labels`.

We work with an arbitrary finite index set `s` and nonnegative real functions
`g u h v`. The normalized products are `p = g*u / g(u)` and `q = h*v / h(v)`,
where `g(u) = ∑ g_i u_i` and `h(v) = ∑ h_i v_i`, both assumed `≥ 1/2`.
The bounds `g(v) ≤ 32X/Y` and `h(u) ≤ 4 + 2Y/k` (coming from Lemma `rapid`
in the manuscript, with `X = φ(k)`, `Y = φ(K)`) are taken as hypotheses.
The Cauchy–Schwarz step is instantiated from Mathlib's
`Finset.sum_mul_sq_le_sq_mul_sq`.
-/

namespace MQWeights

open Finset

/-- normalized product `g*u / g(u)` on a finite index set. -/
noncomputable def normProd {ι : Type*} (s : Finset ι) (g u : ι → ℝ) : ι → ℝ :=
  fun i => g i * u i / ∑ j ∈ s, g j * u j

/-- Finite-sum Cauchy–Schwarz in square-root form. -/
theorem cauchy_sqrt {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    ∑ i ∈ s, Real.sqrt (a i) * Real.sqrt (b i)
      ≤ Real.sqrt (∑ i ∈ s, a i) * Real.sqrt (∑ i ∈ s, b i) := by
  have h1 : (∑ i ∈ s, Real.sqrt (a i) * Real.sqrt (b i)) ^ 2
      ≤ (∑ i ∈ s, Real.sqrt (a i) ^ 2) * ∑ i ∈ s, Real.sqrt (b i) ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq s _ _
  have e1 : ∑ i ∈ s, Real.sqrt (a i) ^ 2 = ∑ i ∈ s, a i :=
    Finset.sum_congr rfl (fun i _ => Real.sq_sqrt (ha i))
  have e2 : ∑ i ∈ s, Real.sqrt (b i) ^ 2 = ∑ i ∈ s, b i :=
    Finset.sum_congr rfl (fun i _ => Real.sq_sqrt (hb i))
  rw [e1, e2] at h1
  have hS : 0 ≤ ∑ i ∈ s, Real.sqrt (a i) * Real.sqrt (b i) :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hA : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg (fun i _ => ha i)
  calc ∑ i ∈ s, Real.sqrt (a i) * Real.sqrt (b i)
      = Real.sqrt ((∑ i ∈ s, Real.sqrt (a i) * Real.sqrt (b i)) ^ 2) :=
        (Real.sqrt_sq hS).symm
    _ ≤ Real.sqrt ((∑ i ∈ s, a i) * ∑ i ∈ s, b i) := Real.sqrt_le_sqrt h1
    _ = Real.sqrt (∑ i ∈ s, a i) * Real.sqrt (∑ i ∈ s, b i) := Real.sqrt_mul hA _

/-- `min(p,q) ≤ √(pq)` for nonnegative reals. -/
theorem min_le_sqrt_mul {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    min p q ≤ Real.sqrt (p * q) := by
  have hm : 0 ≤ min p q := le_min hp hq
  have hmm : min p q * min p q ≤ p * q :=
    mul_le_mul (min_le_left p q) (min_le_right p q) hm hp
  calc min p q = Real.sqrt (min p q * min p q) := (Real.sqrt_mul_self hm).symm
    _ ≤ Real.sqrt (p * q) := Real.sqrt_le_sqrt hmm

/-- Scope: Lemma `labels`, overlap estimate. For nonnegative `g,u,h,v` with
`g(u), h(v) ≥ 1/2`, `g(v) ≤ 32X/Y`, `h(u) ≤ 4 + 2Y/k`, `k,X,Y > 0`, we get
`∑ min(p,q) ≤ ∑ √(pq) ≤ 2√(32X(4/Y+2/k))`. -/
theorem label_overlap {ι : Type*} (s : Finset ι) (g u h v : ι → ℝ)
    (hg : ∀ i, 0 ≤ g i) (hu : ∀ i, 0 ≤ u i) (hh : ∀ i, 0 ≤ h i) (hv : ∀ i, 0 ≤ v i)
    (hG : 1 / 2 ≤ ∑ i ∈ s, g i * u i) (hH : 1 / 2 ≤ ∑ i ∈ s, h i * v i)
    (X Y k : ℝ) (hX : 0 < X) (hY : 0 < Y) (hk : 0 < k)
    (hgv : ∑ i ∈ s, g i * v i ≤ 32 * X / Y)
    (hhu : ∑ i ∈ s, h i * u i ≤ 4 + 2 * Y / k) :
    (∑ i ∈ s, min (normProd s g u i) (normProd s h v i)
        ≤ ∑ i ∈ s, Real.sqrt (normProd s g u i * normProd s h v i)) ∧
    (∑ i ∈ s, Real.sqrt (normProd s g u i * normProd s h v i)
        ≤ 2 * Real.sqrt (32 * X * (4 / Y + 2 / k))) := by
  set G := ∑ j ∈ s, g j * u j with hGd
  set H := ∑ j ∈ s, h j * v j with hHd
  have hGpos : 0 < G := by linarith
  have hHpos : 0 < H := by linarith
  have hP : ∀ i, normProd s g u i = g i * u i / G := fun i => rfl
  have hQ : ∀ i, normProd s h v i = h i * v i / H := fun i => rfl
  have hPn : ∀ i, 0 ≤ normProd s g u i := fun i => by
    rw [hP]; exact div_nonneg (mul_nonneg (hg i) (hu i)) hGpos.le
  have hQn : ∀ i, 0 ≤ normProd s h v i := fun i => by
    rw [hQ]; exact div_nonneg (mul_nonneg (hh i) (hv i)) hHpos.le
  refine ⟨Finset.sum_le_sum (fun i _ => min_le_sqrt_mul (hPn i) (hQn i)), ?_⟩
  have hGH : 1 / 2 * (1 / 2) ≤ G * H := mul_le_mul hG hH (by norm_num) hGpos.le
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  have hpt : ∀ i, Real.sqrt (normProd s g u i * normProd s h v i)
      ≤ 2 * (Real.sqrt (g i * v i) * Real.sqrt (h i * u i)) := by
    intro i
    rw [hP, hQ]
    have ha0 : 0 ≤ g i * v i := mul_nonneg (hg i) (hv i)
    have hb0 : 0 ≤ h i * u i := mul_nonneg (hh i) (hu i)
    have hab : 0 ≤ (g i * v i) * (h i * u i) := mul_nonneg ha0 hb0
    have e : g i * u i / G * (h i * v i / H) = (g i * v i) * (h i * u i) / (G * H) := by
      ring
    rw [e]
    have hle : (g i * v i) * (h i * u i) / (G * H) ≤ 4 * ((g i * v i) * (h i * u i)) := by
      rw [div_le_iff₀ (mul_pos hGpos hHpos)]
      nlinarith [mul_nonneg hab (sub_nonneg.2 hGH)]
    calc Real.sqrt ((g i * v i) * (h i * u i) / (G * H))
        ≤ Real.sqrt (4 * ((g i * v i) * (h i * u i))) := Real.sqrt_le_sqrt hle
      _ = 2 * (Real.sqrt (g i * v i) * Real.sqrt (h i * u i)) := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_mul ha0, h4]
  have hA0 : 0 ≤ ∑ i ∈ s, g i * v i :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hg i) (hv i))
  have hB0 : 0 ≤ ∑ i ∈ s, h i * u i :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hh i) (hu i))
  have hcs := cauchy_sqrt s (fun i => g i * v i) (fun i => h i * u i)
    (fun i => mul_nonneg (hg i) (hv i)) (fun i => mul_nonneg (hh i) (hu i))
  have hXY : 0 ≤ 32 * X / Y := div_nonneg (by linarith) hY.le
  have hAB : (∑ i ∈ s, g i * v i) * (∑ i ∈ s, h i * u i)
      ≤ 32 * X / Y * (4 + 2 * Y / k) := mul_le_mul hgv hhu hB0 hXY
  have heq : 32 * X / Y * (4 + 2 * Y / k) = 32 * X * (4 / Y + 2 / k) := by
    field_simp
  have hsq := Real.sqrt_le_sqrt hAB
  calc ∑ i ∈ s, Real.sqrt (normProd s g u i * normProd s h v i)
      ≤ ∑ i ∈ s, 2 * (Real.sqrt (g i * v i) * Real.sqrt (h i * u i)) :=
        Finset.sum_le_sum (fun i _ => hpt i)
    _ = 2 * ∑ i ∈ s, Real.sqrt (g i * v i) * Real.sqrt (h i * u i) := by
        rw [Finset.mul_sum]
    _ ≤ 2 * (Real.sqrt (∑ i ∈ s, g i * v i) * Real.sqrt (∑ i ∈ s, h i * u i)) := by
        linarith
    _ = 2 * Real.sqrt ((∑ i ∈ s, g i * v i) * (∑ i ∈ s, h i * u i)) := by
        rw [Real.sqrt_mul hA0]
    _ ≤ 2 * Real.sqrt (32 * X / Y * (4 + 2 * Y / k)) := by linarith
    _ = 2 * Real.sqrt (32 * X * (4 / Y + 2 / k)) := by rw [heq]

/-- The L1 identity `∑|p-q| = 2 - 2∑ min(p,q)` for the normalized products. -/
theorem l1_eq {ι : Type*} (s : Finset ι) (g u h v : ι → ℝ)
    (hG : 0 < ∑ i ∈ s, g i * u i) (hH : 0 < ∑ i ∈ s, h i * v i) :
    ∑ i ∈ s, |normProd s g u i - normProd s h v i|
      = 2 - 2 * ∑ i ∈ s, min (normProd s g u i) (normProd s h v i) := by
  have hp1 : ∑ i ∈ s, normProd s g u i = 1 := by
    show ∑ i ∈ s, g i * u i / ∑ j ∈ s, g j * u j = 1
    simp only [div_eq_mul_inv]
    rw [← Finset.sum_mul]
    exact mul_inv_cancel₀ hG.ne'
  have hq1 : ∑ i ∈ s, normProd s h v i = 1 := by
    show ∑ i ∈ s, h i * v i / ∑ j ∈ s, h j * v j = 1
    simp only [div_eq_mul_inv]
    rw [← Finset.sum_mul]
    exact mul_inv_cancel₀ hH.ne'
  have hpt : ∀ i ∈ s, |normProd s g u i - normProd s h v i|
      = normProd s g u i + normProd s h v i
        - 2 * min (normProd s g u i) (normProd s h v i) := by
    intro i _
    rcases le_total (normProd s g u i) (normProd s h v i) with hle | hle
    · rw [min_eq_left hle, abs_of_nonpos (by linarith)]; ring
    · rw [min_eq_right hle, abs_of_nonneg (by linarith)]; ring
  rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, hp1, hq1]
  ring

/-- Scope: Lemma `labels`, separation. Under the hypotheses of `label_overlap`,
if `2√(32X(4/Y+2/k)) ≤ δ` then the L1 distance satisfies `∑|p-q| ≥ 2 - 2δ`. -/
theorem label_separation {ι : Type*} (s : Finset ι) (g u h v : ι → ℝ)
    (hg : ∀ i, 0 ≤ g i) (hu : ∀ i, 0 ≤ u i) (hh : ∀ i, 0 ≤ h i) (hv : ∀ i, 0 ≤ v i)
    (hG : 1 / 2 ≤ ∑ i ∈ s, g i * u i) (hH : 1 / 2 ≤ ∑ i ∈ s, h i * v i)
    (X Y k δ : ℝ) (hX : 0 < X) (hY : 0 < Y) (hk : 0 < k)
    (hgv : ∑ i ∈ s, g i * v i ≤ 32 * X / Y)
    (hhu : ∑ i ∈ s, h i * u i ≤ 4 + 2 * Y / k)
    (hδ : 2 * Real.sqrt (32 * X * (4 / Y + 2 / k)) ≤ δ) :
    2 - 2 * δ ≤ ∑ i ∈ s, |normProd s g u i - normProd s h v i| := by
  obtain ⟨h1, h2⟩ := label_overlap s g u h v hg hu hh hv hG hH X Y k hX hY hk hgv hhu
  rw [l1_eq s g u h v (by linarith) (by linarith)]
  linarith

end MQWeights

#print axioms MQWeights.label_overlap
#print axioms MQWeights.label_separation
