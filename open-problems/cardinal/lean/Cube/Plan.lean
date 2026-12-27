import Cube.Chord

/-! Direct transport plans and the trace required by one nonzero charge. -/

namespace Cube.Chord

open Finset
noncomputable section

variable {M I : Type*} [Fintype M] [Fintype I]

/-- A plan transporting the negative to the positive part of a signed weight vector.
The first site is the source. -/
structure Plan (u : M → ℝ) (p : M → M → ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ p x y
  out : ∀ x, ∑ y, p x y = max (-u x) 0
  recv : ∀ y, ∑ x, p x y = max (u y) 0

variable {u : M → ℝ} {p : M → M → ℝ}

lemma Plan.bounds (hp : Plan u p) {x y : M} (h : 0 < p x y) :
    p x y ≤ -u x ∧ p x y ≤ u y := by
  constructor
  · have hh : p x y ≤ ∑ z, p x z :=
      single_le_sum (f := p x) (fun z _ => hp.nonneg x z) (mem_univ y)
    rw [hp.out, le_max_iff] at hh
    exact hh.resolve_right (not_le_of_gt h)
  · have hh : p x y ≤ ∑ z, p z y :=
      single_le_sum (f := fun z => p z y) (fun z _ => hp.nonneg z y) (mem_univ x)
    rw [hp.recv, le_max_iff] at hh
    exact hh.resolve_right (not_le_of_gt h)

lemma Plan.one_way (hp : Plan u p) {x y : M} (h : 0 < p x y) :
    ¬ 0 < p y x := by
  intro he
  linarith [(hp.bounds h).1, (hp.bounds he).2]

lemma Plan.net (hp : Plan u p) (x : M) :
    (∑ z, p z x) - (∑ z, p x z) = u x := by
  rw [hp.recv, hp.out]
  rcases le_total (u x) 0 with h|h
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
    ring
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    ring

lemma Plan.pair (hp : Plan u p) :
    ∑ x, ∑ y, p x y * (u y - u x) = ∑ x, u x ^ 2 := by
  simp only [mul_sub, sum_sub_distrib]
  rw [sum_comm (f := fun x y => p x y * u y), ← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  rw [← sum_mul, ← sum_mul, ← sub_mul, hp.net, sq]

variable {W : Submodule ℝ (EuclideanSpace ℝ M)} (b : OrthonormalBasis I ℝ W)

def bill (p : M → M → ℝ) (x y : M) : ℝ :=
  if 0 < p x y then energy b x y else 0

lemma Plan.edge_bill (v : W) (hp : Plan v.val p) (x y : M) :
    2 * (p x y * (v.val y - v.val x)) ≤ ‖v‖ ^ 2 * bill b p x y := by
  unfold bill
  split_ifs with h
  · obtain ⟨hl, hr⟩ := hp.bounds h
    have e : 2 * p x y ≤ v.val y - v.val x := by linarith
    have n : 0 ≤ v.val y - v.val x := by linarith
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right e n).trans (by rw [← sq]; exact edge b v x y)
  · rw [le_antisymm (le_of_not_gt h) (hp.nonneg x y)]
    simp

lemma Plan.consume (v : W) (hv : v ≠ 0) (hp : Plan v.val p) :
    2 ≤ ∑ x, ∑ y, bill b p x y := by
  have hn : 0 < ‖v‖ ^ 2 := pow_pos (norm_pos_iff.mpr hv) _
  apply le_of_mul_le_mul_left _ hn
  rw [mul_comm _ 2, sq_coe v, ← hp.pair]
  simp only [mul_sum]
  have h := fun x y => hp.edge_bill b v x y
  simp only [sq_coe v, ← hp.pair] at h
  exact sum_le_sum fun x _ => sum_le_sum fun y _ => h x y

end
end Cube.Chord
