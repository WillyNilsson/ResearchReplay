import MQHist
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# MQDyadicFar: discharging the far-bin hypothesis of `MQHist.bincompare`

A positive mass `p` has dyadic level `f : ℤ` when `2^(-(f+1)) < p ≤ 2^(-f)`.
If two positive masses have levels differing by more than `b`, then the smaller
one is at most `2^{-b}` times the larger one. Zero masses carry arbitrary labels
and are handled separately. This yields the hypothesis `hfar` of `MQHist.bincompare`.
-/

namespace MQDyadicFar

/-- Dyadic level condition, vacuous for nonpositive mass (zero masses get arbitrary labels). -/
def DyadicLevel (p : ℝ) (f : ℤ) : Prop :=
  0 < p → (2 : ℝ) ^ (-(f + 1)) < p ∧ p ≤ (2 : ℝ) ^ (-f)

lemma two_pow_ge_one (k : ℕ) : (1 : ℝ) ≤ 2 ^ k := by
  induction k with
  | zero => norm_num
  | succ n ih => rw [pow_succ]; linarith

lemma inv_two_pow_le_one (k : ℕ) : ((2 : ℝ) ^ k)⁻¹ ≤ 1 := by
  have h1 := two_pow_ge_one k
  have hpos : (0 : ℝ) < 2 ^ k := by linarith
  have hZ : 0 ≤ ((2 : ℝ) ^ k)⁻¹ := inv_nonneg.mpr (le_of_lt hpos)
  have hc : (2 : ℝ) ^ k * ((2 : ℝ) ^ k)⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hpos)
  nlinarith [mul_le_mul_of_nonneg_right h1 hZ]

/-- Key step: if `p` lies above level `f+1`, `q` lies below level `g`, and `f + b < g`,
then `q ≤ p / 2^b` and `q ≤ p`. -/
lemma key {p q : ℝ} {f g : ℤ} {b : ℕ} (hp0 : 0 < p)
    (hp : (2 : ℝ) ^ (-(f + 1)) < p) (hq : q ≤ (2 : ℝ) ^ (-g))
    (hfg : f + (b : ℤ) < g) : q ≤ p / 2 ^ b ∧ q ≤ p := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, g = f + 1 + (b : ℤ) + (k : ℤ) :=
    ⟨(g - f - 1 - (b : ℤ)).toNat, by omega⟩
  have two0 : (2 : ℝ) ≠ 0 := by norm_num
  have h1 : (2 : ℝ) ^ (-g) = (2 : ℝ) ^ (-(f + 1)) * (2 : ℝ) ^ (-((b : ℤ) + (k : ℤ))) := by
    rw [← zpow_add₀ two0]
    congr 1
    omega
  have h2 : (2 : ℝ) ^ (-((b : ℤ) + (k : ℤ))) = ((2 : ℝ) ^ b)⁻¹ * ((2 : ℝ) ^ k)⁻¹ := by
    rw [zpow_neg, zpow_add₀ two0, zpow_natCast, zpow_natCast, mul_inv]
  have hY0 : 0 ≤ ((2 : ℝ) ^ b)⁻¹ := inv_nonneg.mpr (by linarith [two_pow_ge_one b])
  have hZ0 : 0 ≤ ((2 : ℝ) ^ k)⁻¹ := inv_nonneg.mpr (by linarith [two_pow_ge_one k])
  have hZ1 := inv_two_pow_le_one k
  have hY1 := inv_two_pow_le_one b
  have hX0 : 0 ≤ ((2 : ℝ) ^ b)⁻¹ * ((2 : ℝ) ^ k)⁻¹ := mul_nonneg hY0 hZ0
  have hXY : ((2 : ℝ) ^ b)⁻¹ * ((2 : ℝ) ^ k)⁻¹ ≤ ((2 : ℝ) ^ b)⁻¹ := by
    calc ((2 : ℝ) ^ b)⁻¹ * ((2 : ℝ) ^ k)⁻¹ ≤ ((2 : ℝ) ^ b)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left hZ1 hY0
      _ = ((2 : ℝ) ^ b)⁻¹ := mul_one _
  have hA : q ≤ (2 : ℝ) ^ (-(f + 1)) * (((2 : ℝ) ^ b)⁻¹ * ((2 : ℝ) ^ k)⁻¹) := by
    rw [h1, h2] at hq
    exact hq
  have e1 : (2 : ℝ) ^ (-(f + 1)) * (((2 : ℝ) ^ b)⁻¹ * ((2 : ℝ) ^ k)⁻¹)
      ≤ p * (((2 : ℝ) ^ b)⁻¹ * ((2 : ℝ) ^ k)⁻¹) :=
    mul_le_mul_of_nonneg_right (le_of_lt hp) hX0
  have e2 : p * (((2 : ℝ) ^ b)⁻¹ * ((2 : ℝ) ^ k)⁻¹) ≤ p * ((2 : ℝ) ^ b)⁻¹ :=
    mul_le_mul_of_nonneg_left hXY (le_of_lt hp0)
  have e3 : p * ((2 : ℝ) ^ b)⁻¹ ≤ p := by
    calc p * ((2 : ℝ) ^ b)⁻¹ ≤ p * 1 := mul_le_mul_of_nonneg_left hY1 hp0.le
      _ = p := mul_one p
  refine ⟨?_, by linarith⟩
  rw [div_eq_mul_inv]
  linarith

-- Scope: pointwise far-bin estimate for positive masses at actual dyadic levels.
theorem far_of_dyadic {p q : ℝ} {f g : ℤ} (b : ℕ) (hp0 : 0 < p) (hq0 : 0 < q)
    (hpl : (2 : ℝ) ^ (-(f + 1)) < p) (hpu : p ≤ (2 : ℝ) ^ (-f))
    (hql : (2 : ℝ) ^ (-(g + 1)) < q) (hqu : q ≤ (2 : ℝ) ^ (-g))
    (hfar : (b : ℤ) < |f - g|) :
    min p q ≤ max p q / 2 ^ b := by
  rcases lt_abs.mp hfar with h | h
  · obtain ⟨h1, h2⟩ := key (p := q) (q := p) (f := g) (g := f) (b := b) hq0 hql hpu
      (by omega)
    rw [min_eq_left h2, max_eq_right h2]
    exact h1
  · obtain ⟨h1, h2⟩ := key (p := p) (q := q) (f := f) (g := g) (b := b) hp0 hpl hqu
      (by omega)
    rw [min_eq_right h2, max_eq_left h2]
    exact h1

-- Scope: nonnegative masses; a zero mass may carry an arbitrary integer label.
theorem far_of_dyadic_nonneg {p q : ℝ} {f g : ℤ} (b : ℕ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hfp : DyadicLevel p f) (hgq : DyadicLevel q g) (hfar : (b : ℤ) < |f - g|) :
    min p q ≤ max p q / 2 ^ b := by
  have hpos : (0 : ℝ) < 2 ^ b := by linarith [two_pow_ge_one b]
  have hR : 0 ≤ max p q / 2 ^ b := div_nonneg (le_trans hp (le_max_left p q)) hpos.le
  rcases hp.lt_or_eq with hp' | hp'
  · rcases hq.lt_or_eq with hq' | hq'
    · exact far_of_dyadic b hp' hq' (hfp hp').1 (hfp hp').2 (hgq hq').1 (hgq hq').2 hfar
    · exact le_trans (le_trans (min_le_right p q) hq'.symm.le) hR
  · exact le_trans (le_trans (min_le_left p q) hp'.symm.le) hR

-- Scope: the hypothesis `hfar` of `MQHist.bincompare` for weight functions with
-- dyadic labels (zero masses arbitrary).
theorem hfar_of_levels {Γ : Type*} (p q : Γ → ℝ) (hp : ∀ γ, 0 ≤ p γ) (hq : ∀ γ, 0 ≤ q γ)
    (f g : Γ → ℤ) (hf : ∀ γ, DyadicLevel (p γ) (f γ)) (hg : ∀ γ, DyadicLevel (q γ) (g γ))
    (b : ℕ) :
    ∀ γ, (b : ℤ) < |f γ - g γ| → min (p γ) (q γ) ≤ max (p γ) (q γ) / 2 ^ b :=
  fun γ h => far_of_dyadic_nonneg b (hp γ) (hq γ) (hf γ) (hg γ) h

-- Scope: the same with arbitrarily permuted weights (and their labels) on both sides.
theorem hfar_of_levels_perm {Γ : Type*} (p q : Γ → ℝ) (hp : ∀ γ, 0 ≤ p γ)
    (hq : ∀ γ, 0 ≤ q γ) (f g : Γ → ℤ) (hf : ∀ γ, DyadicLevel (p γ) (f γ))
    (hg : ∀ γ, DyadicLevel (q γ) (g γ)) (σ τ : Γ ≃ Γ) (b : ℕ) :
    ∀ γ, (b : ℤ) < |f (σ γ) - g (τ γ)| →
      min (p (σ γ)) (q (τ γ)) ≤ max (p (σ γ)) (q (τ γ)) / 2 ^ b :=
  hfar_of_levels (fun γ => p (σ γ)) (fun γ => q (τ γ)) (fun γ => hp (σ γ))
    (fun γ => hq (τ γ)) (fun γ => f (σ γ)) (fun γ => g (τ γ)) (fun γ => hf (σ γ))
    (fun γ => hg (τ γ)) b

-- Scope: `MQHist.bincompare` with `hfar` discharged by dyadic levels; the
-- shifted-overlap bound `hov` remains a hypothesis as in MQHist.
theorem bincompare_dyadic {Γ : Type*} [Fintype Γ] (p q : Γ → ℝ) (hp : ∀ γ, 0 ≤ p γ)
    (hq : ∀ γ, 0 ≤ q γ) (hp1 : ∑ γ, p γ = 1) (hq1 : ∑ γ, q γ = 1)
    (f g : Γ → ℤ) (hf : ∀ γ, DyadicLevel (p γ) (f γ)) (hg : ∀ γ, DyadicLevel (q γ) (g γ))
    (b : ℕ) (hb : 1 ≤ b) (δ ρ ρ' : ℝ)
    (hov : ∀ d : ℤ, -(b : ℤ) ≤ d → d ≤ b → MQHist.shiftOverlap p q f g d ≤ δ + ρ + ρ') :
    ∑ γ, min (p γ) (q γ) ≤ 2 / 2 ^ b + (2 * b + 1) * (δ + ρ + ρ') :=
  MQHist.bincompare p q hp hq hp1 hq1 f g b hb δ ρ ρ'
    (hfar_of_levels p q hp hq f g hf hg b) hov

end MQDyadicFar

#print axioms MQDyadicFar.far_of_dyadic
#print axioms MQDyadicFar.far_of_dyadic_nonneg
#print axioms MQDyadicFar.hfar_of_levels
#print axioms MQDyadicFar.hfar_of_levels_perm
#print axioms MQDyadicFar.bincompare_dyadic
