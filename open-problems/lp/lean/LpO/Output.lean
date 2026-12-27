import LpO.Local

/-!
# Conditional averages in the output
The estimates are stated for every finite set of output coordinates.
-/
noncomputable section
open Finset
open scoped ENNReal
namespace LpO

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ}

def mean {A : Type*} [Fintype A] (f : A → Seq p) : Seq p :=
  (Fintype.card A : ℝ)⁻¹ • ∑ a, f a

theorem mean_apply {A : Type*} [Fintype A] (f : A → Seq p) (j : ℕ) :
    mean f j = av fun a ↦ f a j := by
  simp [av,mean]

theorem mean_near {A : Type*} [Fintype A] [Nonempty A] {f : A → Seq p}
    {z : Seq p} {C : ℝ} (h : ∀ a, dist (f a) z ≤ C) :
    dist (mean f) z ≤ C := by
  have hc : (Fintype.card A : ℝ) ≠ 0 := by positivity
  have he : mean f - z =
      (Fintype.card A : ℝ)⁻¹ • ∑ a, (f a - z) := by
    rw [sum_sub_distrib,smul_sub,sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℝ,
      inv_smul_smul₀ hc]
    rfl
  rw [dist_eq_norm,he,norm_smul,Real.norm_of_nonneg (by positivity)]
  apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity :
    0 ≤ (Fintype.card A : ℝ)⁻¹)).trans
  exact av.le fun a ↦ by simpa [dist_eq_norm] using h a

def half (g : Bits k → Seq p) (i : Fin k) (b : Bool) :=
  mean (fun e ↦ g (Function.update e i b))

theorem half_apply (g : Bits k → Seq p) (i : Fin k) (b : Bool) (j : ℕ) :
    half g i b j = fix i b (fun e ↦ g e j) := mean_apply _ _

def inc (p : ℝ≥0∞) [Fact (1 ≤ p)] (s : Finset ℕ) (u v : Seq p) :=
  ∑ j ∈ s, (maz p.toReal (u j) - maz p.toReal (v j))^2

omit [Fact (1 ≤ p)] in
theorem av_bound {g : Bits k → Seq p} (z : Seq p) (hp : 0 < p.toReal)
    {r : ℝ} (h : ∀ e, en (g e) z ≤ r) (s : Finset ℕ) :
    ∑ j ∈ s, av (fun e ↦ |g e j - z j|^p.toReal) ≤ r := by
  rw [← av.sum]
  apply av.le
  intro e
  exact (lp.sum_rpow_le_norm_rpow hp (g e-z) s).trans (h e)

theorem local_output {d C R : ℝ} (hp : 2 ≤ p.toReal) (hd : 0 < d)
    {g : Bits k → Seq p} {z : Seq p}
    (hr : ∀ e, ‖g e‖ ^ p.toReal ≤ R) (hc : ∀ e, dist (g e) z ≤ C) (s : Finset ℕ) :
    ∑ i, inc p s (half g i true) (half g i false) ≤
      factor p.toReal * (R / d^2 + d^(p.toReal-2) * C^p.toReal) := by
  have hp' : 0 < p.toReal := by linarith
  have h₀ : ∑ j ∈ s, av (fun e ↦ |g e j|^p.toReal) ≤ R := by
    simpa using av_bound (g := g) 0 hp' (r := R) (by simpa [en] using hr) s
  have h₁ := av_bound (g := g) z hp' (r := C^p.toReal)
    (fun e ↦ Real.rpow_le_rpow (norm_nonneg _) (by rw [← dist_eq_norm]; exact hc e) hp'.le) s
  simp only [inc,half_apply]
  rw [Finset.sum_comm]
  apply (Finset.sum_le_sum (s := s)
    (fun j _ ↦ local_scalar hp hd (fun e ↦ g e j) (z j))).trans
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.sum_div,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (add_le_add (div_le_div_of_nonneg_right h₀ (by positivity))
    (mul_le_mul_of_nonneg_left h₁ (by positivity))) (factor_pos hp).le

end LpO
