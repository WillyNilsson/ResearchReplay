import Cube.Support

/-! A finite criterion for linear isometries of sup space. -/

namespace Cube

open Finset

noncomputable section

variable {ι M : Type*} [Fintype ι] [Fintype M] [MetricSpace M]

omit [Fintype M] in
theorem UnitLip.neg {f : M → ℝ} (hf : UnitLip f) : UnitLip (-f) := by
  intro x y
  simp only [Pi.neg_apply]
  linarith [hf y x, dist_comm x y]

/-- Pull a potential back to a functional on the cube. -/
def pull (a : M → ι → ℝ) (f : M → ℝ) : ι → ℝ := ∑ z, f z • a z

omit [MetricSpace M] in
theorem value_pull (a : M → ι → ℝ) (u : ι → ℝ) (f : M → ℝ) :
    value a u f = pull a f ⬝ᵥ u := by
  simp only [value, pull, sum_dotProduct, smul_dotProduct, smul_eq_mul, mul_comm]

omit [MetricSpace M] in
theorem value_neg_potential (a : M → ι → ℝ) (u : ι → ℝ) (f : M → ℝ) :
    value a u (-f) = -value a u f := by
  simp only [value, Pi.neg_apply, mul_neg, sum_neg_distrib]

/-- Bounding all cube signs suffices for contractivity. -/
theorem dot_le_pi_norm {v : ι → ℝ} (h : ∀ s, Sign s → v ⬝ᵥ s ≤ 1) (u : ι → ℝ) :
    v ⬝ᵥ u ≤ ‖u‖ := by
  let s : ι → ℝ := fun i => if 0 ≤ v i then 1 else -1
  have hs : Sign s := by intro i; unfold s; split <;> simp
  calc
    _ ≤ (v ⬝ᵥ s) * ‖u‖ := by
      unfold dotProduct
      rw [sum_mul]
      refine sum_le_sum fun i _ => ?_
      have he := norm_le_pi_norm u i
      rw [Real.norm_eq_abs] at he
      by_cases hv : 0 ≤ v i
      · simp only [s, hv, if_true, mul_one]
        exact mul_le_mul_of_nonneg_left (abs_le.mp he).2 hv
      · simp only [s, hv, if_false, mul_neg, mul_one, neg_mul]
        simpa using mul_le_mul_of_nonpos_left (abs_le.mp he).1 (not_le.mp hv).le
    _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right (h s hs) (norm_nonneg u)

theorem isometric_of_certificate {a : M → ι → ℝ}
    (hm : ∑ z, a z = 0)
    (hu : ∀ s, Sign s → ∀ f, UnitLip f → value a s f ≤ 1)
    (hl : ∀ i, ∃ f, UnitLip f ∧ ∀ u, value a u f = u i) :
    Isometric a := by
  refine ⟨hm, fun u => ⟨?_, ?_⟩⟩
  · rintro _ ⟨f, hf, rfl⟩
    rw [value_pull]
    exact dot_le_pi_norm (fun s hs => by rw [← value_pull]; exact hu s hs f hf) u
  · intro b hb
    have hh (f : M → ℝ) (hf : UnitLip f) : value a u f ≤ b := hb (Set.mem_image_of_mem _ hf)
    have h0 : 0 ≤ b := by
      simpa [value] using hh (fun _ => 0) (by intro x y; simp)
    refine (pi_norm_le_iff_of_nonneg h0).mpr fun i => ?_
    obtain ⟨f, hf, he⟩ := hl i
    rw [Real.norm_eq_abs, abs_le, ← he u]
    exact ⟨neg_le.mp (by simpa only [value_neg_potential] using hh _ hf.neg), hh f hf⟩

end
end Cube
