module

public import Nilsson.FiniteCycleUniversal
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-!
# Logarithmic growth, defect recovery and the one-section criterion

The positive leading asymptotic from compact character integration
is an external input. The limit in (D) and the comparisons below are
deduced from that input.
-/

@[expose] public section
noncomputable section
namespace Nilsson.FiniteCycle

open Filter Real
open scoped Topology

/-- Ratio to the exponential term times the dimension correction.
c m denotes the cycle rank on the m-th power. -/
def ratio (b : ℕ) (c : ℕ → ℕ) (h : ℝ) (a : ℕ) : ℝ :=
  (c (2*a):ℝ) / ((b:ℝ)^(2*a) * (a:ℝ)^(-h/2))

def Exponent (b : ℕ) (c : ℕ → ℕ) (h : ℝ) : Prop :=
  Tendsto (fun a : ℕ => 2 * (2*a*log b - log (c (2*a))) / log a) atTop (𝓝 h)

theorem logarithm {b : ℕ} {c : ℕ → ℕ} {h C : ℝ} (hb : 0 < b) (hC : 0 < C)
    (asymptotic : Tendsto (ratio b c h) atTop (𝓝 C)) : Exponent b c h := by
  have hc : ∀ᶠ a in atTop, 0 < ratio b c h a := asymptotic.eventually (lt_mem_nhds hC)
  have he : Tendsto (fun a : ℕ => log a) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hg : Tendsto (fun a => log (ratio b c h a)) atTop (𝓝 (log C)) :=
    (Real.continuousAt_log hC.ne').tendsto.comp asymptotic
  have ht := (tendsto_const_nhds (x := h)).sub ((hg.div_atTop he).const_mul 2)
  rw [mul_zero,sub_zero] at ht
  apply ht.congr'
  filter_upwards [hc,eventually_gt_atTop 1] with a ha ha'
  have ha₁ : (1:ℝ) < a := by exact_mod_cast ha'
  have ha₀ : (0:ℝ) < a := lt_trans zero_lt_one ha₁
  have hl := (Real.log_pos ha₁).ne'
  have hn : (c (2*a):ℝ) ≠ 0 := by
    intro hz
    rw [ratio,hz,zero_div] at ha
    exact lt_irrefl _ ha
  have hb' : (b:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hx := pow_ne_zero (2*a) hb'
  have hy := (Real.rpow_pos_of_pos ha₀ (-h/2)).ne'
  simp only [ratio,Real.log_div hn (mul_ne_zero hx hy),Real.log_mul hx hy,
    Real.log_rpow ha₀,Real.log_pow,Nat.cast_mul,Nat.cast_ofNat]
  field_simp
  ring

def g (r : ℕ) (x : ℝ) := x * (x-(-1:ℝ)^r)/2

theorem expansion (r : ℕ) (x s : ℝ) : g r (x+s) = g r x + x*s + g r s := by
  unfold g
  ring

theorem diff {r : ℕ} {s v w C D E : ℝ} (hw : w ≠ v)
    (hd : D = g r (v+s)+C) (he : E = g r (w+s)+C) :
    s = (E-D-g r w+g r v)/(w-v) := by
  rw [eq_div_iff (sub_ne_zero.mpr hw),he,hd,expansion,expansion]
  ring

theorem test {J : Type*} {l : Filter J} {v D : J → ℝ} (s C : ℝ) (r : ℕ)
    (hv : Tendsto v l atTop) (he : ∀ᶠ j in l, D j = g r (v j+s)+C) :
    Tendsto (fun j => (D j - g r (v j))/v j) l (𝓝 s) := by
  have ht := (tendsto_const_nhds (x := s)).add (hv.const_div_atTop (g r s+C))
  rw [add_zero] at ht
  apply ht.congr'
  filter_upwards [he,hv.eventually (eventually_gt_atTop 0)] with j hj hvj
  simp only [hj,expansion]
  have hn := hvj.ne'
  field_simp
  ring

theorem small {v s C : ℕ} (r : ℕ) (h : g r ((v:ℝ)+s)+C-g r v < v) : s = 0 := by
  by_contra hn
  have hs : (1:ℝ) ≤ s := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hr : (-1:ℝ)^r ≤ 1 := by
    rw [neg_one_pow_eq_ite]
    split <;> norm_num
  have hg : 0 ≤ g r s :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (hr.trans hs))) (by norm_num)
  have hvs := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg v : (0:ℝ) ≤ v)
  rw [expansion] at h
  linarith [(Nat.cast_nonneg C : (0:ℝ) ≤ C)]

end Nilsson.FiniteCycle

#print axioms Nilsson.FiniteCycle.logarithm
#print axioms Nilsson.FiniteCycle.diff
#print axioms Nilsson.FiniteCycle.test
#print axioms Nilsson.FiniteCycle.small
