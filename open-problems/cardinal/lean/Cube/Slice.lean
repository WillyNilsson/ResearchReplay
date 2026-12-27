import Cube.Group

/-! Removing the lowest remaining level and keeping the boundary terms exact. -/

namespace Cube.Flux

open Finset Real
noncomputable section

variable {M : Type*} [Fintype M] {s g : Finset M} {h u : M → ℝ} {θ : ℝ}

lemma Ascends.zero (ha : Ascends h u) : ∑ y, u y = 0 := by
  classical
  obtain ⟨p, hp, _⟩ := ha
  rw [closed_sum hp (by simp)]
  simp

lemma Upper.strip [DecidableEq M] (hs : Upper h s) (h0 : s.Nonempty)
    (hn : ∃ x y, h x < h y) :
    ∃ g, g.Nonempty ∧ First h s g ∧ g.card < Fintype.card M ∧ Upper h (s \ g) := by
  obtain ⟨z, hz, hmin⟩ := exists_min_image s h h0
  let g := s.filter (fun x => h x = h z)
  refine ⟨g, ⟨z, mem_filter.mpr ⟨hz, rfl⟩⟩, ?_, ?_, ?_⟩
  · refine ⟨filter_subset _ _, ?_⟩
    intro x hx y hy
    rw [(mem_filter.mp hx).2]
    exact hmin y hy
  · obtain ⟨x, y, hxy⟩ := hn
    by_cases hx : x ∈ g
    · apply card_lt_univ_of_notMem (x := y)
      intro hy
      exact hxy.ne ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
    · exact card_lt_univ_of_notMem hx
  · intro x hx y hxy
    obtain ⟨hx, hxg⟩ := mem_sdiff.mp hx
    refine mem_sdiff.mpr ⟨hs x hx _ hxy, ?_⟩
    intro hy
    exact hxg (mem_filter.mpr ⟨hx, le_antisymm (hxy.trans (mem_filter.mp hy).2.le) (hmin x hx)⟩)

def position (θ : ℝ) (s : Finset M) : ℝ := π - s.card * θ

omit [Fintype M] in

lemma pos_step [DecidableEq M] (hg : g ⊆ s) :
    position θ (s \ g) = position θ s + g.card * θ := by
  simp only [position, card_sdiff_of_subset hg, Nat.cast_sub (card_le_card hg)]
  ring

lemma pos_nonneg (ht : Angle θ) (hc : Fintype.card M * θ = π) (s : Finset M) :
    0 ≤ position θ s := by
  exact sub_nonneg.mpr (hc ▸ mul_le_mul_of_nonneg_right
    (by exact_mod_cast card_le_univ s) ht.1.le)

omit [Fintype M] in
lemma pos_le (ht : Angle θ) (s : Finset M) : position θ s ≤ π :=
  sub_le_self _ (mul_nonneg (by positivity) ht.1.le)

lemma pos_start (ht : Angle θ) (hc : Fintype.card M * θ = π) (hs : position θ s = 0) :
    s = univ := by
  have he := (sub_eq_zero.mp hs).symm.trans hc.symm
  have hcard : (s.card : ℝ) = Fintype.card M := mul_right_cancel₀ ht.1.ne' he
  exact eq_univ_of_card _ (by exact_mod_cast hcard)

omit [Fintype M] in
lemma pos_end (ht : Angle θ) (hs : position θ s = π) : s = ∅ := by
  have hz : (s.card : ℝ) * θ = 0 := by unfold position at hs; linarith
  have hcard := (mul_eq_zero.mp hz).resolve_right ht.1.ne'
  exact card_eq_zero.mp (by exact_mod_cast hcard)

end
end Cube.Flux
