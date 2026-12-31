module

public import Nilsson.KugaRotation
public import Mathlib.Tactic.Ring

/-! On the plane the Clifford circle projects to the double angle. -/
@[expose] public section
noncomputable section
namespace Nilsson.Kuga
open CliffordAlgebra Module LinearMap

variable {K T : Type*} [Field K] [AddCommGroup T] [Module K T]
    (Q : QuadraticForm K T)

local notation "C" => CliffordAlgebra Q

variable (E : Plane Q) (t : Circle K)

def doubleAngle : Circle K where
  c := t.c*t.c - t.s*t.s
  s := 2*t.c*t.s
  norm := by
    calc
      _ = (t.c*t.c + t.s*t.s)^2 := by ring
      _ = _ := by rw [t.norm,one_pow]

theorem norm_two {x : T} (h : Q x = 1) : Q.polarBilin x x = 2 := by
  rw [Q.polarBilin_apply_apply,Q.polar_self,h,two_smul,one_add_one_eq_two]

theorem parallel (x : T) : x + t.s • ((-t.s) • ((2:K) • x)) = (doubleAngle t).c • x := by
  rw [smul_smul,smul_smul]
  conv_lhs => lhs; rw [← one_smul K x]
  rw [← add_smul]
  congr 1
  change _ = t.c*t.c - t.s*t.s
  rw [← t.norm]
  ring

theorem transverse (x : T) : t.s • (t.c • ((2:K) • x)) = (doubleAngle t).s • x := by
  rw [smul_smul,smul_smul]
  change ((t.s * t.c * 2) : K) • x = (2 * t.c * t.s) • x
  rw [show t.s * t.c * 2 = 2 * t.c * t.s by ring]

variable [CharZero K] [FiniteDimensional K T] (hn : Regular Q)

theorem rotation_e :
    rotation Q E t hn E.e = (doubleAngle t).c • E.e - (doubleAngle t).s • E.f := by
  have hf : Q.polarBilin E.f E.e = Q.polarBilin E.e E.f := (polar_symm Q).eq E.f E.e
  rw [rotation_apply,turn,across,along,hf,E.ef,norm_two Q E.ee,
    zero_smul,zero_smul,zero_sub,add_zero,smul_neg,smul_add,smul_neg,
    add_comm (-_),← add_assoc,parallel,transverse,sub_eq_add_neg]

theorem rotation_f :
    rotation Q E t hn E.f = (doubleAngle t).s • E.e + (doubleAngle t).c • E.f := by
  rw [rotation_apply,turn,across,along,E.ef,norm_two Q E.ff,zero_smul,zero_smul,sub_zero,
    zero_add,smul_add,add_left_comm,parallel,transverse]

end Nilsson.Kuga

