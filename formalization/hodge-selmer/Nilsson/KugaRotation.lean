module

public import Nilsson.KugaRotor

/-! Projection of the half-angle action by conjugation on the regular
representation. No assertion about a lift of a general isometry is used. -/
@[expose] public section
noncomputable section
namespace Nilsson.Kuga
open CliffordAlgebra Module LinearMap

variable {K T : Type*} [Field K] [AddCommGroup T] [Module K T]
    (Q : QuadraticForm K T)

local notation "C" => CliffordAlgebra Q

variable (E : Plane Q) (t : Circle K)

def along (x : T) : T := Q.polarBilin E.e x • E.e + Q.polarBilin E.f x • E.f

def across (x : T) : T := Q.polarBilin E.f x • E.e - Q.polarBilin E.e x • E.f

def turn (x : T) : T := x + t.s • (t.c • across Q E x + (-t.s) • along Q E x)

theorem across_mul (x : T) : ι Q (across Q E x) * rotor Q E = ι Q (along Q E x) := by
  rw [across,along,map_sub,map_smul,map_smul,sub_mul,smul_mul_assoc,smul_mul_assoc,
    e_mul,f_mul,smul_neg,sub_neg_eq_add,add_comm,map_add,map_smul,map_smul]

theorem spinor_relation (x : T) :
    spinor Q E t.c t.s * ι Q x =
    ι Q x * spinor Q E t.c t.s + t.s • ι Q (across Q E x) := by
  have he : rotor Q E * ι Q x = ι Q x * rotor Q E + ι Q (across Q E x) := by
    rw [add_comm,← sub_eq_iff_eq_add,across,map_sub,map_smul,map_smul]
    exact bracket_pair Q E.e E.f x
  rw [spinor_mul,mul_spinor,he,smul_add,add_assoc]

theorem spinor_conjugate (x : T) :
    spinor Q E t.c t.s * ι Q x * spinor Q E t.c (-t.s) = ι Q (turn Q E t x) := by
  rw [spinor_relation,add_mul,mul_assoc,cancel_spinor Q E _ _ t.norm,mul_one,
    smul_mul_assoc,mul_spinor,across_mul,turn,map_add,map_smul,map_add,map_smul,map_smul]

theorem spin_conjugate (x : T) :
    (spin Q E t).conj (left Q x) = left Q (turn Q E t x) := by
  ext y
  rw [LinearEquiv.conj_apply_apply,left_apply,left_apply]
  change spinor Q E t.c t.s * (ι Q x * (spinor Q E t.c (-t.s) * y)) = _
  rw [← mul_assoc,← mul_assoc,spinor_conjugate]

theorem spin_normal : Normal Q (spin Q E t) :=
  fun x => ⟨turn Q E t x,(spin_conjugate Q E t x).symm⟩

variable [CharZero K] [FiniteDimensional K T] (hn : Regular Q)

def rotation := motion Q hn (spin Q E t) (spin_normal Q E t)

theorem spin_action : Action Q (spin Q E t) (rotation Q E t hn) :=
  action Q hn (spin Q E t) _

theorem rotation_apply (x : T) : rotation Q E t hn x = turn Q E t x := by
  apply left_inj Q hn
  rw [← spin_action,spin_conjugate]

theorem rotation_ortho (x : T) : Q (rotation Q E t hn x) = Q x :=
  Action.orthogonal Q _ (spin_action Q E t hn) _

theorem rotation_perp (x : T) (he : Q.polarBilin E.e x = 0) (hf : Q.polarBilin E.f x = 0) :
    rotation Q E t hn x = x := by
  simp only [rotation_apply,turn,across,along,he,hf,zero_smul,add_zero,sub_zero,smul_zero]

end Nilsson.Kuga

