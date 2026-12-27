import Kalton.Splice

/-!
# A projection argument on well-ordered dense sets

We take differences across consecutive initial segments. The argument
at a limit uses only approximation of a single vector by earlier ranges
and the norm bound on the projections.
-/
noncomputable section
open Set Topology

namespace Kalton

universe u

variable {E I : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearOrder I]

structure Resolution (E I : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [LinearOrder I] where
  P : Set I → E →L[ℝ] E
  twice : ∀ s x, P s (P s x) = P s x
  short : ∀ s x, ‖P s x‖ ≤ ‖x‖
  nested : ∀ {s t}, s ⊆ t → (∀ x, P s (P t x) = P s x) ∧ (∀ x, P t (P s x) = P s x)
  earlier : ∀ i x, P (Iio i) x ∈ closure
    (insert (0 : E) {z | ∃ j < i, P (Iic j) z = z})
  full : ∀ x, x ∈ closure (insert (0 : E) {z | ∃ j, P (Iic j) z = z})

namespace Resolution

variable (R : Resolution E I)

def jump (i : I) := R.P (Iic i) - R.P (Iio i)

theorem jump_apply (i : I) (x : E) :
    R.jump i x = R.P (Iic i) x - R.P (Iio i) x := rfl

theorem jump_proj (i : I) (x : E) : R.jump i (R.jump i x) = R.jump i x := by
  have h := R.nested (Iio_subset_Iic_self (a := i))
  simp only [jump_apply,map_sub,twice,h.1,h.2,sub_self,sub_zero]

theorem jump_orth (i j : I) (h : i ≠ j) (x : E) :
    R.jump i (R.jump j x) = 0 := by
  rw [jump_apply,jump_apply,map_sub,map_sub]
  rcases lt_or_gt_of_ne h with h | h
  · have u := Iic_subset_Iio.mpr h
    have v := Iio_subset_Iic_self.trans u
    rw [(R.nested (u.trans Iio_subset_Iic_self)).1,(R.nested u).1,
      (R.nested (v.trans Iio_subset_Iic_self)).1,(R.nested v).1,sub_self,sub_self,sub_zero]
  · have u := Iic_subset_Iio.mpr h
    have v := Iio_subset_Iic_self.trans u
    rw [(R.nested (u.trans Iio_subset_Iic_self)).2, (R.nested (v.trans Iio_subset_Iic_self)).2,
      (R.nested u).2,(R.nested v).2,sub_self]

theorem by_closure (x : E) (g : StrongDual ℝ E) (s : Set I)
    (hx : x ∈ closure (insert (0 : E) {z | ∃ j ∈ s, R.P (Iic j) z = z}))
    (h : ∀ i ∈ s, g (R.P (Iic i) x) = 0) : g x = 0 := by
  by_contra hn
  have hp := norm_pos_iff.mpr hn
  let b := 2 * (‖g‖ + 1)
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨z,hz,hclose⟩ := Metric.mem_closure_iff.mp hx (‖g x‖/b) (by positivity)
  rw [dist_eq_norm,lt_div_iff₀ hb] at hclose
  unfold b at hclose
  rcases hz with rfl | ⟨j,hj,hz⟩
  · rw [sub_zero] at hclose
    linarith [g.le_opNorm x,norm_nonneg x]
  have hu : ‖x - R.P (Iic j) x‖ ≤ 2 * ‖x-z‖ := by
    have ha := norm_sub_le (x-z) (R.P (Iic j) (x-z))
    have hh := R.short (Iic j) (x-z)
    rw [map_sub,hz,sub_sub_sub_cancel_right] at ha
    rw [map_sub,hz] at hh
    linarith
  have he := (g.le_opNorm _).trans (mul_le_mul_of_nonneg_left hu (norm_nonneg g))
  rw [map_sub, h j hj,sub_zero] at he
  linarith [norm_nonneg (x-z)]

variable [WellFoundedLT I]

theorem jump_total (x : E) (g : StrongDual ℝ E) (h : ∀ i, g (R.jump i x) = 0) :
    g x = 0 := by
  have hn (i : I) : g (R.P (Iic i) x) = 0 := by
    refine (wellFounded_lt (α := I)).induction (C := fun j ↦ g (R.P (Iic j) x) = 0) i ?_
    · intro i ih
      have he := h i
      rw [jump_apply,map_sub,sub_eq_zero] at he
      rw [he]
      apply R.by_closure _ g (Iio i) (R.earlier i x)
      intro j hj
      rw [(R.nested (Iic_subset_Iio.mpr hj)).1]
      exact ih j (mem_Iio.mp hj)
  apply R.by_closure _ g univ
  · simpa only [mem_univ,true_and] using R.full x
  · exact fun i _ ↦ hn i

def split : Splitting E := ⟨I,R.jump,R.jump_proj,R.jump_orth,R.jump_total⟩

end Resolution
end Kalton
