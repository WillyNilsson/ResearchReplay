import Cube.Rays

/-! The sharp projective bound of Section 9. -/

namespace Cube.Flux

open Finset Real
noncomputable section

variable {M X : Type*} [Fintype M] [NormedAddCommGroup X] [NormedSpace ℝ X]
  {P : M → X} {T : X →ₗ[ℝ] EuclideanSpace ℝ M} {v w : X} {r θ : ℝ}

lemma sq_euclidean (x : EuclideanSpace ℝ M) : ‖x‖^2 = ∑ z, (x z)^2 := by
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]

lemma Along.ratio (ht : Angle θ) (hc : Fintype.card M * θ = π)
    (hv : Along P T v) (hd : Along P T (w - r • v))
    {l : X →ₗ[ℝ] ℝ} (hl : l v = 1) (he : l w = r) :
    sin θ * ‖T v‖ * |r| ≤ ‖T w‖ := by
  by_cases hr : r = 0
  · simp [hr]
  have hs := hv.ascends (show 0 < l v by rw [hl]; norm_num)
  have heq : ∀ s, Upper (fun z => l (P z)) s →
      ∑ z ∈ s, (r⁻¹ • T w) z = ∑ z ∈ s, T v z := by
    intro s h
    have hl' : l (w - r • v) = 0 := by
      rw [map_sub, map_smul, hl, he, smul_eq_mul, mul_one, sub_self]
    have h₀ := hd.zero hl' h
    simp only [map_sub, map_smul, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      sum_sub_distrib, ← mul_sum] at h₀
    simp only [PiLp.smul_apply, smul_eq_mul, ← mul_sum]
    rw [sub_eq_zero.mp h₀, inv_mul_cancel_left₀ hr]
  have hb : sin θ * ‖T v‖ ≤ ‖r⁻¹ • T w‖ := by
    rw [← sq_le_sq₀ (mul_nonneg ht.sin.le (norm_nonneg _)) (norm_nonneg _),
        mul_pow, sq_euclidean, sq_euclidean]
    exact compare ht hc hs heq
  rw [norm_smul, Real.norm_eq_abs, abs_inv, inv_mul_eq_div] at hb
  exact (le_div_iff₀ (abs_pos.mpr hr)).mp hb

lemma angle_of_card {n : ℕ} (hn : 2 ≤ n) : Angle (π/n) ∧ (n : ℝ) * (π/n) = π := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0 : ℝ) < n := by linarith
  exact ⟨⟨div_pos pi_pos hp, div_le_div_of_nonneg_left pi_pos.le (by norm_num) hn'⟩,
    mul_div_cancel₀ _ hp.ne'⟩

/-- Four exposed lines. In the coordinates α, β their slopes are
1, γ, ∞, 0. No ambient dimension assumption is needed. -/
theorem cross_ratio [MetricSpace M] {γ : ℝ}
    (hn : 2 ≤ Fintype.card M)
    (hP : ∀ x y, ‖P y - P x‖ ≤ dist x y)
    (hb : ∀ u, ∑ z, T u z • P z = u)
    (hv : Vertex T v) (hw : Vertex T w)
    (hx : Vertex T (v - w)) (hy : Vertex T (w - γ • v))
    {α β : X →ₗ[ℝ] ℝ} (ha : α v = 1) (ha' : α w = 1)
    (hd : β v = 1) (hd' : β w = γ) :
    |γ| ≤ 1 / sin (π / Fintype.card M) ^ 2 := by
  obtain ⟨ht, hc⟩ := angle_of_card hn
  have h₁ := Along.ratio ht hc (hw.along hP hb)
    (show Along P T (v - (1:ℝ) • w) by rw [one_smul]; exact hx.along hP hb) ha' ha
  have h₂ := Along.ratio ht hc (hv.along hP hb) (hy.along hP hb) hd hd'
  rw [abs_one, mul_one] at h₁
  have hz : T v ≠ 0 := by
    intro he
    have hu := hb v
    rw [he] at hu
    simp at hu
    rw [← hu, map_zero] at ha
    exact zero_ne_one ha
  rw [le_div_iff₀ (pow_pos ht.sin 2)]
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hz)
  linarith [mul_le_mul_of_nonneg_left h₂ ht.sin.le]

end
end Cube.Flux
