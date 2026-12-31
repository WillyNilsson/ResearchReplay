module

public import Nilsson.KugaRegular
public import Mathlib.LinearAlgebra.Trace

/-! The restriction of the trace form to the Clifford vectors is the
quadratic pairing scaled by the full regular representation dimension. -/
@[expose] public section
noncomputable section
namespace Nilsson.Kuga
open CliffordAlgebra Module LinearMap

variable {K T : Type*} [Field K] [CharZero K] [AddCommGroup T] [Module K T]
    [FiniteDimensional K T] (Q : QuadraticForm K T)

local notation "C" => CliffordAlgebra Q

def left : T →ₗ[K] End K C := (LinearMap.mul K C).comp (ι Q)

omit [FiniteDimensional K T] [CharZero K] in
theorem left_apply (x : T) (y : C) : left Q x y = ι Q x * y := rfl

omit [FiniteDimensional K T] [CharZero K] in
theorem square (x : T) : left Q x * left Q x = Q x • (1 : End K C) := by
  ext y
  rw [mul_apply_eq_comp,left_apply,left_apply,← mul_assoc,ι_sq_scalar,← Algebra.smul_def]
  rfl

omit [FiniteDimensional K T] [CharZero K] in
theorem anti (x y : T) :
    left Q x * left Q y + left Q y * left Q x = Q.polarBilin x y • (1 : End K C) := by
  ext z
  rw [LinearMap.add_apply,mul_apply_eq_comp,mul_apply_eq_comp,left_apply,left_apply,left_apply,left_apply,
    ← mul_assoc,← mul_assoc,← add_mul,ι_mul_ι_add_swap,← Algebra.smul_def]
  rfl

def testing : End K C →ₗ[K] Dual K T :=
  { toFun := fun X => (trace K C).comp ((mulLeft K X).comp (left Q))
    map_add' := by
      intro X Y
      ext t
      simp only [comp_apply,mulLeft_apply,add_mul,map_add,LinearMap.add_apply]
    map_smul' := by
      intro a X
      ext t
      simp only [comp_apply,mulLeft_apply,smul_mul_assoc,map_smul,LinearMap.smul_apply,RingHom.id_apply] }

def pair : T →ₗ[K] Dual K T := (testing Q).comp (left Q)

omit [FiniteDimensional K T] [CharZero K] in
theorem testing_apply (X : End K C) (y : T) :
    testing Q X y = trace K C (X * left Q y) := rfl

omit [FiniteDimensional K T] [CharZero K] in
theorem pair_apply (x y : T) :
    pair Q x y = trace K C (left Q x * left Q y) := rfl

theorem trace_pair (x y : T) :
    2 * pair Q x y = (finrank K C : K) * Q.polarBilin x y := by
  let : FiniteDimensional K C := finite Q
  have he := congrArg (trace K C) (anti Q x y)
  rw [map_add,trace_mul_comm K (left Q y),← two_mul,map_smul,trace_one,smul_eq_mul,mul_comm
    (Q.polarBilin x y)] at he
  exact he

theorem pair_inj (hn : Regular Q) : Function.Injective (pair Q) := by
  intro x y he
  apply hn
  ext t
  apply mul_left_cancel₀ (size_ne_zero Q)
  rw [← trace_pair,← trace_pair,he]

theorem left_inj (hn : Regular Q) : Function.Injective (left Q) :=
  fun _ _ he => pair_inj Q hn (congrArg (testing Q) he)

def duality (hn : Regular Q) : T ≃ₗ[K] Dual K T :=
  LinearEquiv.ofInjectiveOfFinrankEq (pair Q) (pair_inj Q hn) Subspace.dual_finrank_eq.symm

end Nilsson.Kuga
