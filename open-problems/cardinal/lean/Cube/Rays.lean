import Cube.Exposed
import Cube.Flux

/-! Vertices specified by non-normalized representatives of their lines. -/

namespace Cube.Flux

open Finset Chord
noncomputable section

variable {M X : Type*} [Fintype M] [NormedAddCommGroup X] [NormedSpace ℝ X]
  {P : M → X} {T : X →ₗ[ℝ] EuclideanSpace ℝ M} {v : X}

def Along (P : M → X) (T : X →ₗ[ℝ] EuclideanSpace ℝ M) (v : X) : Prop :=
  ∃ p, Plan (T v) p ∧ ∀ x y, 0 < p x y → ∃ t : ℝ, 0 < t ∧ P y - P x = t • v

lemma Along.scale (hv : Along P T v) {r : ℝ} (hr : 0 < r) : Along P T (r • v) := by
  obtain ⟨p, hp, he⟩ := hv
  refine ⟨fun x y => r * p x y, ?_, ?_⟩
  · rw [map_smul]
    constructor
    · exact fun x y => mul_nonneg hr.le (hp.nonneg x y)
    · intro x
      rw [← mul_sum, hp.out, mul_max_of_nonneg _ _ hr.le]
      simp [PiLp.smul_apply]
    · intro y
      rw [← mul_sum, hp.recv, mul_max_of_nonneg _ _ hr.le]
      simp [PiLp.smul_apply]
  · intro x y he'
    obtain ⟨t, ht, ht'⟩ := he x y (pos_of_mul_pos_right he' hr.le)
    exact ⟨t / r, div_pos ht hr, by rw [smul_smul, div_mul_cancel₀ _ hr.ne', ht']⟩

lemma Along.ascends (hv : Along P T v) {l : X →ₗ[ℝ] ℝ} (hl : 0 < l v) :
    Ascends (fun z => l (P z)) (T v) := by
  obtain ⟨p, hp, he⟩ := hv
  refine ⟨p, hp, ?_⟩
  intro x y h
  obtain ⟨t, ht, he⟩ := he x y h
  rw [← sub_pos, ← map_sub, he, map_smul, smul_eq_mul]
  exact mul_pos ht hl

lemma Along.zero (hv : Along P T v) {l : X →ₗ[ℝ] ℝ} (hl : l v = 0)
    {s : Finset M} (hs : Upper (fun z => l (P z)) s) :
    ∑ z ∈ s, T v z = 0 := by
  obtain ⟨p, hp, he⟩ := hv
  apply stationary hp hs
  intro x y h
  obtain ⟨t, _, he⟩ := he x y h
  symm
  rw [← sub_eq_zero, ← map_sub, he, map_smul, hl, smul_zero]

variable [MetricSpace M]

/-- A positive multiple of v is an exposed unit point whose charge has
transportation cost at most one. -/
def Vertex (T : X →ₗ[ℝ] EuclideanSpace ℝ M) (v : X) : Prop :=
  ∃ r : ℝ, 0 < r ∧ (∃ f, Exposes f (r • v)) ∧
    ∃ p, Plan (T (r • v)) p ∧ ∑ x, ∑ y, p x y * dist x y ≤ 1

lemma Vertex.along (hv : Vertex T v)
    (hP : ∀ x y, ‖P y - P x‖ ≤ dist x y)
    (hb : ∀ u, ∑ z, T u z • P z = u) : Along P T v := by
  obtain ⟨r, hr, ⟨f, hf⟩, p, hp, hc⟩ := hv
  have ha : Along P T (r • v) := by
    refine ⟨p, hp, ?_⟩
    intro x y he
    have hn : x ≠ y := by
      rintro rfl
      exact hp.one_way he he
    exact ⟨dist x y, dist_pos.mpr hn, hp.align hf hP (hb _) hc he⟩
  simpa only [inv_smul_smul₀ hr.ne'] using ha.scale (inv_pos.mpr hr)

end
end Cube.Flux
