module

public import Nilsson.WaveGrid
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Abel

/-! The two commutator identities and Laplacian in the proof of lem:abstract. -/
@[expose] public section
noncomputable section
namespace Nilsson.Wave
open Module LinearMap
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

def lap (D A : End ℝ V) : End ℝ V := D*A + A*D

theorem lap_commute {E D A F : End ℝ V} (hd : D*D = 0)
    (hc : Commute D E) (ha : E*A - A*E = -(F*D-D*F)) :
    Commute E (lap D A) := by
  apply sub_eq_zero.mp
  calc
    E * lap D A - lap D A * E = (E*A-A*E)*D + D*(E*A-A*E) := by
      unfold lap
      simp only [mul_add, add_mul, sub_mul, mul_sub, mul_assoc]
      rw [hc.eq, ← mul_assoc E D, ← hc.eq, mul_assoc]
      abel
    _ = 0 := by
      rw [ha]
      simp only [neg_mul, mul_neg, sub_mul, mul_sub, mul_assoc, hd, mul_zero,
        ← mul_assoc D D, zero_mul]
      abel

variable {X Y : Axis V} (R : Rotation X) (S : Rotation Y)

def adj (D : End ℝ V) : End ℝ V := -(S.conjugate (R.conjugate D))

namespace Along
variable (h : Along X Y) (g : Along Y X)
include h

theorem conjugate_commutator (T : End ℝ V) :
    X.E * S.conjugate T - S.conjugate T * X.E = S.conjugate (X.E*T-T*X.E) := by
  ext x
  apply S.w.injective
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, map_sub, ← h.rot_op, S.turn_conj]

include g

theorem adj_swap (D : End ℝ V) : adj R S D = adj S R D := by
  unfold adj
  congr 1
  apply LinearMap.ext
  intro x
  apply S.w.injective
  apply R.w.injective
  rw [h.rot_rot g R S (R.conjugate _ _),S.turn_conj,R.turn_conj,
    R.turn_conj,S.turn_conj,h.rot_rot g]

omit h in
theorem adj_grade {D : End ℝ V} (hd : Step X D) {k : ℤ} {x : V} (hx : x ∈ X.G k) :
    adj R S D x ∈ X.G (k+1) := by
  apply (X.G (k+1)).neg_mem
  change S.w.symm (R.w.symm (D (R.w (S.w x)))) ∈ X.G (k+1)
  apply g.across_inv S
  have hh := R.reflect_inv (hd.lower _ _ (R.reflect (g.across S _ _ hx)))
  rwa [show -(-k-1) = k+1 by omega] at hh

omit g in
theorem kahler {D : End ℝ V} (hx : Step X D) (hy : Step Y D) :
    X.E * adj R S D - adj R S D * X.E = -(S.F*D-D*S.F) := by
  rw [adj, mul_neg,neg_mul,neg_sub_neg]
  rw [← neg_sub,h.conjugate_commutator, R.rotate_step hx, R.standard hx, S.rotate_step hy]

omit g in
theorem lap_action {D : End ℝ V} (hx : Step X D) (hy : Step Y D) (hd : D*D = 0) :
    Commute X.E (lap D (adj R S D)) :=
  lap_commute hd hx.comm (h.kahler R S hx hy)

omit h in
theorem lap_grade {D : End ℝ V} (hx : Step X D) {k : ℤ} {x : V} (hk : x ∈ X.G k) :
    lap D (adj R S D) x ∈ X.G k := by
  have hl := hx.lower _ _ (adj_grade R S g hx hk)
  have hr := adj_grade R S g hx (hx.lower _ _ hk)
  rw [add_sub_cancel_right] at hl
  rw [sub_add_cancel] at hr
  exact add_mem hl hr

end Along
end Nilsson.Wave
