module

public import Nilsson.KugaRotor
public import Nilsson.KugaComm

/-! A bilinear form invariant under the complex structure of a plane
is preserved by the entire circle, over any field. -/
@[expose] public section
noncomputable section
namespace Nilsson.Kuga
open CliffordAlgebra Module LinearMap

variable {K T : Type*} [Field K] [AddCommGroup T] [Module K T]
    (Q : QuadraticForm K T)

local notation "C" => CliffordAlgebra Q

variable (E : Plane Q) (t : Circle K)
variable (P : LinearMap.BilinForm K (CliffordAlgebra Q))

def Polarized : Prop := ∀ a b, P (rotor Q E * a) (rotor Q E * b) = P a b

theorem rotor_adjoint (hp : Polarized Q E P) (a b : C) :
    P (rotor Q E * a) b = -P a (rotor Q E * b) := by
  rw [← hp a (rotor Q E * b),← mul_assoc,rotor_sq,neg_one_mul,map_neg,neg_neg]

theorem spin_compatible (hp : Polarized Q E P) :
    Compatible Q (spin Q E t) P where
  right a b := (mul_assoc (spinor Q E t.c t.s) a b).symm
  parity a := by
    change spinor Q E t.c t.s * involute a = involute (spinor Q E t.c t.s * a)
    rw [map_mul,spinor_even]
  polar a b := by
    rw [spin_apply,spin_apply]
    unfold Polarized at hp
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,hp,
      rotor_adjoint Q E P hp,smul_neg,smul_add,smul_smul]
    rw [mul_comm t.s t.c,add_assoc,← add_assoc (-((t.c * t.s) • P a (rotor Q E * b))),
      neg_add_cancel,zero_add,
      ← add_smul,t.norm,one_smul]

end Nilsson.Kuga

