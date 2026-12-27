import Cube.Directions

/-! The segment constraint for an exposed unit direction in a finite factorization. -/

namespace Cube.Chord

open Finset
noncomputable section

variable {M X : Type*} [Fintype M] [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A functional exposing a unit vector. -/
structure Exposes (f : X →ₗ[ℝ] ℝ) (v : X) : Prop where
  unit : ‖v‖ = 1
  top : f v = 1
  bound : ∀ u, ‖u‖ ≤ 1 → f u ≤ 1
  unique : ∀ u, ‖u‖ ≤ 1 → f u = 1 → u = v

variable {f : X →ₗ[ℝ] ℝ} {v u : X} {t : ℝ}

lemma Exposes.scaled (hf : Exposes f v) (ht : 0 < t) (hu : ‖u‖ ≤ t) :
    f u ≤ t ∧ (f u = t → u = t • v) := by
  have hn : ‖t⁻¹ • u‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht), inv_mul_le_iff₀ ht, mul_one]
    exact hu
  constructor
  · have h := hf.bound _ hn
    rw [map_smul, smul_eq_mul, inv_mul_le_iff₀ ht, mul_one] at h
    exact h
  · intro h
    have e : f (t⁻¹ • u) = 1 := by
      rw [map_smul, smul_eq_mul, h, inv_mul_cancel₀ ht.ne']
    rw [← hf.unique _ hn e, smul_inv_smul₀ ht.ne']

variable {p : M → M → ℝ} {a : M → ℝ}

lemma Plan.sum_pairing (hp : Plan a p) (g : M → ℝ) :
    ∑ x, ∑ y, p x y * (g y - g x) = ∑ x, a x * g x := by
  simp only [mul_sub, sum_sub_distrib]
  rw [sum_comm (f := fun x y => p x y * g y), ← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  rw [← sum_mul, ← sum_mul, ← sub_mul, hp.net]

variable [MetricSpace M] {P : M → X}

/-- Exposing the barycentre of the transported charge forces a common direction
for every edge of a plan of cost at most one. -/
lemma Plan.align (hp : Plan a p) (hf : Exposes f v)
    (hP : ∀ x y, ‖P y - P x‖ ≤ dist x y)
    (hb : ∑ x, a x • P x = v) (hc : ∑ x, ∑ y, p x y * dist x y ≤ 1)
    {z w : M} (he : 0 < p z w) :
    P w - P z = dist z w • v := by
  have hs : ∑ x, ∑ y, p x y * (f (P y) - f (P x)) = 1 := by
    rw [hp.sum_pairing (fun x => f (P x))]
    have h := congrArg f hb
    simpa only [map_sum, map_smul, smul_eq_mul, hf.top] using h
  let slack (x y : M) := p x y * (dist x y - (f (P y) - f (P x)))
  have hn : ∀ x y, 0 ≤ slack x y := by
    intro x y
    apply mul_nonneg (hp.nonneg x y)
    apply sub_nonneg.mpr
    by_cases h : x = y
    · simp [h]
    · have hdist : 0 < dist x y := dist_pos.mpr h
      rw [← map_sub]
      exact (hf.scaled hdist (hP x y)).1
  have hl : ∑ x, ∑ y, slack x y ≤ 0 := by
    simp only [slack, mul_sub (p _ _) (dist _ _), sum_sub_distrib]
    linarith
  have hz : slack z w ≤ 0 := by
    refine le_trans ?_ hl
    exact (single_le_sum (f := slack z) (fun y _ => hn z y) (mem_univ w)).trans
      (single_le_sum (f := fun x => ∑ y, slack x y)
        (fun x _ => sum_nonneg fun y _ => hn x y) (mem_univ z))
  have hz' := le_antisymm hz (hn z w)
  have heq : f (P w - P z) = dist z w := by
    rw [map_sub]
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hz').resolve_left he.ne')).symm
  have hzw : z ≠ w := by
    rintro rfl
    exact hp.one_way he he
  exact (hf.scaled (dist_pos.mpr hzw) (hP z w)).2 heq

end
end Cube.Chord
