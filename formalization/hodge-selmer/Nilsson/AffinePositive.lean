module

public import Nilsson.AffineSegment

/-!
For a balanced network of positively parameterized edges, every edge
and every vertex in each connected component lies over one horizontal
torus point. No external assumption on the period tensor is needed.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Affine.Network

variable {m : ℕ} {τ : Fin m → ℝ} {E Vtx : Type*} [Fintype E] [Fintype Vtx] [DecidableEq Vtx]
    (B : Network τ E Vtx)

abbrev Positive := ∀ a, Segment τ (B.point (B.src a)) (B.initial a)
    (B.point (B.dst a)) (B.terminal a) (B.chain a)

def adjacent (v w : Vtx) : Prop := ∃ a, B.src a = v ∧ B.dst a = w

theorem point_balance (i : Fin m) :
    ∑ a, B.point (B.dst a) (g i) * (B.terminal a (g i) : ℝ) =
      ∑ a, B.point (B.src a) (g i) * (B.initial a (g i) : ℝ) := by
  have he (f : E → Vtx) (v : E → Tangent ℚ m) :
      ∑ a, B.point (f a) (g i) * (v a (g i) : ℝ) =
        ∑ z, B.point z (g i) * (((∑ a, if f a = z then v a else 0) (g i) : ℚ) : ℝ) := by
    simp only [Finset.sum_apply,Rat.cast_sum,Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    simp [ite_apply,apply_ite]
  rw [he B.dst,he B.src]
  simp only [B.balance]

theorem total_energy (S : B.Positive) (hτ : LinearIndependent ℚ (parameters τ)) (i : Fin m) :
    ∑ a, (S a).time * ((S a).direction (g i) : ℝ)^2 = 0 := by
  have he : (∑ a, B.chain a (g i,g i)) = 0 := by
    simpa only [Finset.sum_apply] using B.no_horizontal hτ i i
  simp only [Segment.energy,Finset.sum_sub_distrib,B.point_balance,sub_self,
    ← Rat.cast_sum,he,Rat.cast_zero]

theorem positive_slopes (S : B.Positive) (hτ : LinearIndependent ℚ (parameters τ)) :
    ∀ a i, (S a).direction (g i) = 0 := by
  intro a i
  have h := B.total_energy S hτ i
  have he := (Finset.sum_eq_zero_iff_of_nonneg (fun e _ =>
    mul_nonneg (S e).positive.le (sq_nonneg ((S e).direction (g i) : ℝ)))).mp h a
      (Finset.mem_univ _)
  have hz := (mul_eq_zero.mp he).resolve_left (S a).positive.ne'
  exact_mod_cast sq_eq_zero_iff.mp hz

theorem component (S : B.Positive) (hτ : LinearIndependent ℚ (parameters τ)) {v w : Vtx}
    (h : Relation.EqvGen B.adjacent v w) : SameFiber (B.point v) (B.point w) := by
  induction h with
  | rel v w h =>
    obtain ⟨a,rfl,rfl⟩ := h
    exact (S a).endpoints (B.positive_slopes S hτ a)
  | refl => exact SameFiber.refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

theorem positive_fibers (S : B.Positive) (hτ : LinearIndependent ℚ (parameters τ))
    {v : Vtx} {a : E} (hc : Relation.EqvGen B.adjacent v (B.src a)) (t : ℝ) :
    SameFiber (B.point v) (straight (S a).start t (S a).direction) :=
  (B.component S hτ hc).trans ((S a).interior (B.positive_slopes S hτ a) t)

end Nilsson.Affine.Network
