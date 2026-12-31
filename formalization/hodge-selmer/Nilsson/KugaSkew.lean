module

public import Nilsson.KugaBivector
public import Nilsson.KugaCommute

/-! Recognition of the skew operators commuting with the orthogonal image.
In the CM case these distinguish the two conjugate eigenspaces. -/
@[expose] public section
noncomputable section
namespace Nilsson.Kuga
open CliffordAlgebra Module LinearMap

variable {K T : Type*} [Field K] [CharZero K] [AddCommGroup T] [Module K T]
    [FiniteDimensional K T] (Q : QuadraticForm K T) (hn : Regular Q)

local notation "C" => CliffordAlgebra Q
variable {I : Type*} [Fintype I] (b : Basis I K T) (A : End K T)

variable (g : T ≃ₗ[K] T) (hg : ∀ t, Q (g t) = Q t)

omit [CharZero K] in
theorem bivector_invariant (h : ∀ t, g (A t) = A (g t)) :
    lift Q g hg (bivector Q hn b A) = bivector Q hn b A := by
  let B : T →ₗ[K] T →ₗ[K] C := ((left Q).comp A).compl₂ (ι Q)
  unfold bivector
  simp only [map_smul,map_sum,map_mul,lift_vector,h]
  exact congrArg ((2 : K)⁻¹ • ·) (contraction Q hn b g hg B)

theorem bivector_detect (ha : Skew Q A)
    (h : lift Q g hg (bivector Q hn b A) = bivector Q hn b A) (t : T) :
    g (A t) = A (g t) := by
  let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  have he := congrArg (lift Q g hg) (bracket Q hn b A ha t)
  rw [map_sub,map_mul,map_mul,h,lift_vector,lift_vector,bracket Q hn b A ha] at he
  exact Regular.injective Q hn he.symm

end Nilsson.Kuga
