import Oscillation.Gauge
import Mathlib.Data.Fin.VecNotation

namespace Oscillation
noncomputable section

def coeff : Fin 4 → ℝ := ![1, 1, -1, -1]

lemma coeff_sum : ∑ i, coeff i = 0 := by
  norm_num [Fin.sum_univ_succ, coeff]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def corners (x y : V) : Fin 4 → V := ![x,-x,y,-y]

lemma twice {N : V → ℝ} (hN : Gauge N) (x : V) : N (x+x) = 2 * N x := by
  simpa only [two_smul, abs_of_pos (by norm_num : (0:ℝ)<2)] using hN.scale 2 x

lemma rectangle {N : V → ℝ} (hN : Gauge N) (x y : V) {p : ℝ} (hp : 0 < p) :
    (∑ i, ∑ j, coeff i * coeff j * N (corners x y i - corners x y j) ^ p) =
      2 * (2 * N x) ^ p + 2 * (2 * N y) ^ p - 4 * N (x + y) ^ p - 4 * N (x - y) ^ p := by
  have ha (u v : V) : N (-u - v) = N (u+v) := by
    rw [show -u - v = -(u+v) by abel, hN.even]
  have hb (u v : V) : N (v-u) = N (u-v) := by
    rw [← hN.even (v-u), neg_sub]
  have hc (u v : V) : N (-u - -v) = N (u-v) := by
    rw [neg_sub_neg, hb]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, coeff, corners, Matrix.cons_val_zero, Matrix.cons_val_succ]
  simp only [hc]
  simp only [sub_self, hN.zero, Real.zero_rpow hp.ne', ha, sub_neg_eq_add, twice hN,
    hb x y, add_comm y x]
  ring

end
end Oscillation

namespace Oscillation
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] [Nontrivial V] {N : V → ℝ}

theorem superquadratic (hN : Gauge N) {p : ℝ} (hp : 2 < p)
    {C : ℝ} (hC : 0 < C) :
    ∃ m k : ℕ, 0 < m ∧ 0 < k ∧
      Failure C (ballTest (power m k (fun y ↦ N y ^ p))) := by
  obtain ⟨x,hx⟩ := exists_ne (0 : V)
  have hn := hN.positive x hx
  refine negative_type_obstruction hN (by linarith : 1 ≤ p) coeff_sum (x := corners x 0) ?_ hC
  rw [rectangle hN x 0 (by linarith : 0 < p), hN.zero, mul_zero,
    Real.zero_rpow (by linarith : p ≠ 0), add_zero, sub_zero, Real.mul_rpow (by norm_num) hn.le]
  have ht := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2) hp
  rw [Real.rpow_two] at ht
  nlinarith [mul_lt_mul_of_pos_right ht (Real.rpow_pos_of_pos hn p)]

theorem scalar_lp {p : ℝ} (hp : 2 < p) {C : ℝ} (hC : 0 < C) :
    ∃ m k : ℕ, 0 < m ∧ 0 < k ∧
      Failure C (ballTest (fun x : Domain ℝ m k ↦ ∑ j, ∑ u, ∑ i, |x j u i| ^ p)) := by
  have hN : Gauge (fun x : ℝ ↦ |x|) :=
    ⟨continuous_abs, fun _ hx ↦ abs_pos.mpr hx, fun _ _ ↦ abs_mul _ _⟩
  exact superquadratic hN hp hC

omit [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] [Nontrivial V] in
lemma parallelogram_witness (hN : Gauge N) {x y : V}
    (hne : N (x+y)^2 + N (x-y)^2 ≠ 2*N x^2 + 2*N y^2) :
    ∃ u v, N (u+v)^2 + N (u-v)^2 < 2*N u^2 + 2*N v^2 := by
  rcases hne.lt_or_gt with h|h
  · exact ⟨x,y,h⟩
  · refine ⟨x+y,x-y,?_⟩
    rw [show x+y+(x-y) = x+x by abel, show x+y-(x-y) = y+y by abel, twice hN, twice hN]
    nlinarith

theorem non_euclidean (hN : Gauge N) {x y : V}
    (hne : N (x+y)^2 + N (x-y)^2 ≠ 2*N x^2 + 2*N y^2)
    {C : ℝ} (hC : 0 < C) :
    ∃ m k : ℕ, 0 < m ∧ 0 < k ∧
      Failure C (ballTest (power m k (fun y ↦ N y ^ 2))) := by
  obtain ⟨u,v,h⟩ := parallelogram_witness hN hne
  have he : (fun y ↦ N y ^ 2) = (fun y ↦ N y ^ (2:ℝ)) := by simp
  rw [he]
  refine negative_type_obstruction hN (by norm_num : (1:ℝ) ≤ 2) coeff_sum
    (x := corners u v) ?_ hC
  rw [rectangle hN u v (by norm_num : (0:ℝ)<2)]
  simp only [Real.rpow_two]
  nlinarith

end
end Oscillation

