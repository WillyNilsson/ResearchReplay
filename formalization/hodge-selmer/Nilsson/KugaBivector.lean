module

public import Nilsson.KugaContraction

/-! The invariant bivector of a skew operator. We build it as a
Clifford element and recover the operator by its commutator on vectors. -/
@[expose] public section
noncomputable section
namespace Nilsson.Kuga
open CliffordAlgebra Module LinearMap

variable {K T : Type*} [Field K] [CharZero K] [AddCommGroup T] [Module K T]
    [FiniteDimensional K T] (Q : QuadraticForm K T) (hn : Regular Q)

local notation "C" => CliffordAlgebra Q
variable {I : Type*} [Fintype I] (b : Basis I K T) (A : End K T)

def Skew : Prop := ∀ x y, Q.polarBilin (A x) y = -Q.polarBilin x (A y)

def bivector : C := (2 : K)⁻¹ • ∑ i, ι Q (A (b i)) * ι Q (recip Q hn b i)

omit [FiniteDimensional K T] [CharZero K] in
theorem bracket_pair (a b x : T) :
    ι Q a * ι Q b * ι Q x - ι Q x * (ι Q a * ι Q b) =
      Q.polarBilin b x • ι Q a - Q.polarBilin a x • ι Q b := by
  calc
    _ = ι Q a * (ι Q b * ι Q x + ι Q x * ι Q b) -
        (ι Q a * ι Q x + ι Q x * ι Q a) * ι Q b := by
      rw [mul_add,add_mul,mul_assoc,mul_assoc,mul_assoc,add_comm
        (ι Q a * (ι Q x * ι Q b)),add_sub_add_right_eq_sub]
    _ = _ := by
      rw [ι_mul_ι_add_swap,ι_mul_ι_add_swap,← Q.polarBilin_apply_apply,
        ← Q.polarBilin_apply_apply,← Algebra.commutes,← Algebra.smul_def,← Algebra.smul_def]

theorem bracket (ha : Skew Q A) (x : T) :
    bivector Q hn b A * ι Q x - ι Q x * bivector Q hn b A = ι Q (A x) := by
  have ha₁ : ∑ i, Q.polarBilin (recip Q hn b i) x • ι Q (A (b i)) = ι Q (A x) := by
    have e := congrArg (fun y => ι Q (A y)) (sum_dual Q hn b x)
    simp only [map_sum,map_smul] at e
    exact e
  have ha₂ : ∑ i, Q.polarBilin (A (b i)) x • ι Q (recip Q hn b i) = -ι Q (A x) := by
    have e := congrArg (ι Q) (dual_sum Q hn b (A x))
    simp only [map_sum,map_smul] at e
    unfold Skew at ha
    simp only [ha,neg_smul,Finset.sum_neg_distrib,e]
  unfold bivector
  rw [smul_mul_assoc,mul_smul_comm,← smul_sub,Finset.sum_mul,Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  simp only [bracket_pair,Finset.sum_sub_distrib,ha₁,ha₂,sub_neg_eq_add,← two_smul K,
    inv_smul_smul₀ (two_ne_zero : (2:K) ≠ 0)]

end Nilsson.Kuga
