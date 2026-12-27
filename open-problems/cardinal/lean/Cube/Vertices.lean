import Cube.Exposed

/-! Theorem C, cardinality of the vertex directions. -/

namespace Cube.Chord

open Finset Module
noncomputable section

variable {M X J : Type*} [Fintype M] [MetricSpace M] [Fintype J]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

/-- Pullback map written by sites and a lifting into the finite transportation-cost
space. The last condition is the unit-ball criterion via a plan for each vertex.
The Euclidean structure on signed measures is auxiliary. -/
structure Realizes (v : J → X) (P : M → X) (T : X →ₗ[ℝ] EuclideanSpace ℝ M) : Prop where
  lip : ∀ x y, ‖P y - P x‖ ≤ dist x y
  mass : ∀ u, ∑ x, T u x = 0
  moments : ∀ u, ∑ x, T u x • P x = u
  cost : ∀ i, ∃ p, Plan (T (v i)) p ∧ ∑ x, ∑ y, p x y * dist x y ≤ 1

/-- The vertex bound of Theorem C. It holds for every selection of pairwise
different exposed antipodal pairs in any unit ball with the indicated realization. -/
theorem vertex_bound {v : J → X} {P : M → X} {T : X →ₗ[ℝ] EuclideanSpace ℝ M}
    (h : Realizes v P T) (he : ∀ i, ∃ f, Exposes f (v i))
    (hd : ∀ i j, (v i = v j ∨ v i = -v j) → i = j) :
    2 * Fintype.card J ≤ Fintype.card M * finrank ℝ X := by
  choose p hp hc using h.cost
  choose f hf using he
  let w : J → T.range := fun i => T.rangeRestrict (v i)
  have hn : ∀ i, w i ≠ 0 := by
    intro i hi
    have hz : T (v i) = 0 := congrArg Subtype.val hi
    have hb := h.moments (v i)
    simp [hz] at hb
    have hu := (hf i).unit
    rw [← hb, norm_zero] at hu
    exact zero_ne_one hu
  have align : ∀ i x y, 0 < p i x y → P y - P x = dist x y • v i :=
    fun i _ _ => (hp i).align (hf i) h.lip (h.moments (v i)) (hc i)
  have unoriented : ∀ i x y, (0 < p i x y ∨ 0 < p i y x) →
      (P y - P x = dist x y • v i ∨ P y - P x = dist x y • (-v i)) := by
    intro i x y hl
    rcases hl with hxy|hyx
    · exact .inl (align i x y hxy)
    · right
      rw [smul_neg, dist_comm x y, ← align i y x hyx, neg_sub]
  have hs : Separate p := by
    intro i j x y hi hj
    have hxy : x ≠ y := by
      rintro rfl
      have hh := hi.elim id id
      exact (hp i).one_way hh hh
    have inj := smul_right_injective X (dist_pos.mpr hxy).ne'
    apply hd
    rcases unoriented i x y hi with hi'|hi' <;>
      rcases unoriented j x y hj with hj'|hj'
    · exact .inl (inj (hi'.symm.trans hj'))
    · exact .inr (inj (hi'.symm.trans hj'))
    · exact .inr (by simpa using congrArg Neg.neg (inj (hi'.symm.trans hj')))
    · exact .inl (neg_injective (inj (hi'.symm.trans hj')))
  exact (count hn hp hs).trans (Nat.mul_le_mul_left _ T.finrank_range_le)

end
end Cube.Chord
