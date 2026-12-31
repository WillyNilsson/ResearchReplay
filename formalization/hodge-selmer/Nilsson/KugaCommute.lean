module

public import Nilsson.KugaNatural

/-! Working with the commutant of the proposed Hodge group. Invariant
Clifford elements act by endomorphisms in this commutant. -/
@[expose] public section
noncomputable section
namespace Nilsson.Kuga
open CliffordAlgebra Module LinearMap

variable {K T : Type*} [Field K] [CharZero K] [AddCommGroup T] [Module K T]
    [FiniteDimensional K T] (Q : QuadraticForm K T) (hn : Regular Q)

local notation "C" => CliffordAlgebra Q
local notation "Aut" => (C ≃ₗ[K] C)

variable (u v : CliffordAlgebra Q ≃ₗ[K] CliffordAlgebra Q)

variable (P : LinearMap.BilinForm K (CliffordAlgebra Q))
variable (H : Subgroup (CliffordAlgebra Q ≃ₗ[K] CliffordAlgebra Q))

def DoubleComm : Prop :=
  ∀ f : End K C, (∀ v ∈ H, ∀ x, v (f x) = f (v x)) → ∀ x, u (f x) = f (u x)

def EndFix (z : C) : Prop := ∀ v ∈ H, ∀ x, v (z * x) = z * v x

omit [CharZero K] [FiniteDimensional K T] in
theorem DoubleComm.compatible (hH : ∀ v ∈ H, Compatible Q v P)
    (hu : DoubleComm Q u H) (hP : ∀ x y, P (u x) (u y) = P x y) :
    Compatible Q u P where
  right x y := hu (mulRight K y) (fun v hv a => (hH v hv).right a y) x
  parity := hu involute.toLinearMap (fun v hv => (hH v hv).parity)
  polar := hP

variable (g : T ≃ₗ[K] T) (hg : ∀ t, Q (g t) = Q t)

omit [CharZero K] [FiniteDimensional K T] in
theorem Action.mul (ha : Action Q u g) (z x : C) :
    u (z * x) = lift Q g hg z * u x := by
  induction z using CliffordAlgebra.left_induction Q with
  | algebraMap r => rw [AlgHom.commutes,← Algebra.smul_def,← Algebra.smul_def,map_smul]
  | add z w hz hw => rw [add_mul,map_add,hz,hw,map_add,add_mul]
  | ι_mul z t hz =>
    rw [mul_assoc,Action.intertwine Q u ha,hz,map_mul,lift_vector,mul_assoc]

omit [CharZero K] [FiniteDimensional K T] in
theorem Action.fixed (hu : DoubleComm Q u H) (ha : Action Q u g)
    {z : C} (hz : EndFix Q H z) :
    lift Q g hg z = z := by
  have he : u (z * u.symm 1) = z * u (u.symm 1) :=
    hu (mulLeft K z) hz _
  rwa [Action.mul Q u g hg ha,LinearEquiv.apply_symm_apply,mul_one,mul_one] at he

include hn in
theorem Action.fixes_vector (hu : DoubleComm Q u H) (ha : Action Q u g)
    {t : T} (ht : EndFix Q H (ι Q t)) : g t = t := by
  let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  have he := Action.fixed Q u H g (Action.orthogonal Q u ha) hu ha ht
  rw [lift_vector] at he
  exact Regular.injective Q hn he

end Nilsson.Kuga
