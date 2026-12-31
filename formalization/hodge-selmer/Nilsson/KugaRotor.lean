module

public import Nilsson.KugaBivector

/-! A spin circle in an arbitrary normalized orthogonal plane. -/
@[expose] public section
noncomputable section
namespace Nilsson.Kuga
open CliffordAlgebra Module LinearMap

variable {K T : Type*} [Field K] [AddCommGroup T] [Module K T]
    (Q : QuadraticForm K T)

local notation "C" => CliffordAlgebra Q

structure Plane where
  e : T
  f : T
  ee : Q e = 1
  ff : Q f = 1
  ef : Q.polarBilin e f = 0

structure Circle (k : Type*) [Field k] where
  c : k
  s : k
  norm : c * c + s * s = 1

variable (E : Plane Q) (t : Circle K)

def rotor := ι Q E.e * ι Q E.f

theorem swap : ι Q E.f * ι Q E.e = -(ι Q E.e * ι Q E.f) := by
  apply eq_neg_of_add_eq_zero_right
  rw [ι_mul_ι_add_swap,← Q.polarBilin_apply_apply,E.ef,map_zero]

theorem e_mul : ι Q E.e * rotor Q E = ι Q E.f := by
  rw [rotor,← mul_assoc,ι_sq_scalar,E.ee,map_one,one_mul]

theorem f_mul : ι Q E.f * rotor Q E = -ι Q E.e := by
  rw [rotor,← mul_assoc,swap,neg_mul,mul_assoc,ι_sq_scalar,E.ff,map_one,mul_one]

theorem rotor_sq : rotor Q E * rotor Q E = -1 := by
  change ι Q E.e * ι Q E.f * rotor Q E = _
  rw [mul_assoc,f_mul,mul_neg,ι_sq_scalar,E.ee,map_one]

theorem rotor_even : involute (rotor Q E) = rotor Q E := by
  rw [rotor,map_mul,involute_ι,involute_ι,neg_mul_neg]

def spinor (a b : K) : C := a • (1 : C) + b • rotor Q E

theorem spinor_even (a b : K) : involute (spinor Q E a b) = spinor Q E a b := by
  rw [spinor,map_add,map_smul,map_smul,map_one,rotor_even]

theorem spinor_mul (a b : K) (x : C) :
    spinor Q E a b * x = a • x + b • (rotor Q E * x) := by
  rw [spinor,add_mul,smul_mul_assoc,one_mul,smul_mul_assoc]

theorem mul_spinor (a b : K) (x : C) :
    x * spinor Q E a b = a • x + b • (x * rotor Q E) := by
  rw [spinor,mul_add,mul_smul_comm,mul_smul_comm,mul_one]

theorem cancel_spinor (a b : K) (e : a * a + b * b = 1) :
    spinor Q E a b * spinor Q E a (-b) = 1 := by
  rw [spinor_mul,mul_spinor,rotor_sq,smul_neg,neg_smul,neg_neg,spinor,neg_smul,
    smul_add,smul_add,smul_neg,smul_smul,smul_smul,smul_smul,smul_smul,
    mul_comm b a,add_add_add_comm,add_assoc,← add_assoc ((a*b) • rotor Q E),
    add_neg_cancel,zero_add,← add_smul,e,one_smul]

def spin : C ≃ₗ[K] C where
  toFun x := spinor Q E t.c t.s * x
  invFun x := spinor Q E t.c (-t.s) * x
  left_inv x := by
    have e := cancel_spinor Q E t.c (-t.s) (by rw [neg_mul_neg,t.norm])
    rw [neg_neg] at e
    dsimp only
    rw [← mul_assoc,e,one_mul]
  right_inv x := by dsimp only; rw [← mul_assoc,cancel_spinor Q E _ _ t.norm,one_mul]
  map_add' _ _ := mul_add _ _ _
  map_smul' _ _ := mul_smul_comm _ _ _

theorem spin_apply (x : C) : spin Q E t x = t.c • x + t.s • (rotor Q E * x) :=
  spinor_mul Q E t.c t.s x

theorem sign_spin : spin Q E ⟨-1,0,by simp⟩ = LinearEquiv.neg K := by
  ext x
  simp only [spin_apply,neg_smul,zero_smul,add_zero,one_smul,LinearEquiv.neg_apply]

end Nilsson.Kuga

