module

public import Nilsson.SwitchHessian
public import Nilsson.Cross

/-!
Coordinate form of the Hessian in §7.1. The carry is an entrywise
product in the chosen coordinates of W. Each other matrix entry is the
polarization of a homogeneous quadratic in the joint directions.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Hessian
open Obstruction Module

variable {C W : Type*} [AddCommGroup C] [Module F C] [AddCommGroup W] [Module F W]
  {I J : Type*} [Fintype I] [Fintype J] [LinearOrder J]

omit [LinearOrder J] in
theorem expand_form (d : Basis J F C) (q : Form F C) (A B : C) :
    q A B = ∑ i, ∑ j, d.repr A i * d.repr B j * q (d i) (d j) := by
  conv_lhs => rw [← d.sum_repr A, ← d.sum_repr B]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]
  simp only [mul_left_comm]

/-- Every alternating binary form is the polar form of the diagonal
evaluation of a bilinear form. We take its strict upper triangle. -/
theorem triangular_polar (d : Basis J F C) (q : Form F C) (hq : ∀ A, q A A = 0) :
    ∃ r : Form F C, ∀ A B, q A B = r (A+B) (A+B) - r A A - r B B := by
  let c (i : J) : C →ₗ[F] F := d.coord i
  let r : Form F C :=
    ∑ i, ∑ j, (if i < j then q (d i) (d j) else 0) • rankOne (c i) (c j)
  have e (A B : C) :
      r A B = ∑ i, ∑ j, (if i < j then q (d i) (d j) else 0) *
        (d.repr A i * d.repr B j) := by
    unfold r
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    rfl
  have symmetry (A B : C) : q A B = q B A := by
    have h := hq (A+B)
    simp only [map_add, LinearMap.add_apply, hq, zero_add, add_zero] at h
    exact add_left_cancel (h.trans (twice (q B A)).symm)
  refine ⟨r, fun A B => ?_⟩
  have h : q A B = r A B + r B A := by
    rw [expand_form d q A B, e A B, e B A]
    conv_rhs => rhs; rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hij, hij.not_gt, mul_comm]
    · simp [hq]
    · simp [hji, hji.not_gt, symmetry (d j) (d i), mul_comm]
  rw [h]
  simp only [map_add, LinearMap.add_apply]
  abel

namespace Frame

attribute [local instance] Frame.uGroup Frame.zGroup Frame.uModule Frame.zModule

variable (P : Frame C W)

/-- The first variation tested on one ordered pair. -/
def entry (y x : W) : C →ₗ[F] F where
  toFun A := P.test y (P.L A (P.w x))
  map_add' := by intros; simp only [map_add, LinearMap.add_apply]
  map_smul' := by intros; simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply]

/-- Subtracting the coordinate carry leaves an alternating form on C. -/
def remainder (y x : W) : Form F C :=
  crossEval P.b y x - rankOne (P.entry y x) (P.entry y x)

theorem alternating (y x : W) (A : C) : P.remainder y x A A = 0 := by
  change P.b A A y x - P.entry y x A * P.entry y x A = 0
  rw [show ∀ z : F, z*z = z by decide, sub_eq_zero]
  exact P.b_diag A y x

/-- Equation `eq:hessian` in any fixed basis of W, with the input in
the column. The same Q is used before and after the cuts by
`Switch.hessian`. No coordinate of a different twist is excluded
from the quadratic term. -/
theorem coordinates (d : Basis I F W) (c : Basis J F C) :
    ∃ Q R : I → I → Form F C, (∀ i j A, Q i j A A = 0) ∧
      (∀ i j A B, Q i j A B =
        R i j (A+B) (A+B) - R i j A A - R i j B B) ∧
      ∀ A B y x, P.b A B y x =
        ∑ i, ∑ j, d.repr y i * d.repr x j *
          (P.entry (d i) (d j) A * P.entry (d i) (d j) B + Q i j A B) := by
  choose R hR using fun i j =>
    triangular_polar c (P.remainder (d i) (d j)) (P.alternating (d i) (d j))
  refine ⟨fun i j => P.remainder (d i) (d j), R,
    fun i j => P.alternating (d i) (d j), hR, fun A B y x => ?_⟩
  rw [expand_form d (P.b A B)]
  have he (z w : W) :
      P.entry z w A * P.entry z w B + P.remainder z w A B = P.b A B z w := by
    change P.entry z w A * P.entry z w B +
      (P.b A B z w - P.entry z w A * P.entry z w B) = _
    abel
  simp only [he]

end Frame
end Nilsson.Hessian
