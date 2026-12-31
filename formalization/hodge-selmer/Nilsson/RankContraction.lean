module

public import Nilsson.RankAdjoint
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! The inverse-matrix contraction of ranks.tex, Lemma bad, in dual-basis
coordinates. This proof includes nonorthogonal and alternating bases. -/
@[expose] public section
noncomputable section
namespace Nilsson.CycleRank
open Module LinearMap

variable {k V E : Type*} [Field k] [AddCommGroup V] [Module k V]
  [AddCommGroup E] [Module k E] (P : Pairing k V)

def Pairing.tensor (x y : V) : End k V := (P.B x).smulRight y

namespace Pairing
variable {ι : Type*} [Fintype ι] (b : Basis ι k V)

def inverseBasis (i : ι) := P.B.symm (b.coord i)

omit [Fintype ι] in
theorem inverseBasis_apply (i : ι) (x : V) :
    P.B (P.inverseBasis b i) x = b.repr x i := by
  rw [inverseBasis,P.B.apply_symm_apply]
  rfl

theorem reconstruction (q : End k V) :
    (∑ i, P.tensor (P.inverseBasis b i) (q (b i))) = q := by
  ext x
  rw [LinearMap.sum_apply]
  simp only [tensor,smulRight_apply,inverseBasis_apply,← map_smul,← map_sum,b.sum_repr]

theorem contraction [DecidableEq ι] (q : End k V) (hq : P.adj q = q) (e : IsIdempotentElem q) :
    (∑ i, ∑ j, P.B (P.inverseBasis b i) (P.inverseBasis b j) * P.B (q (b i)) (q (b j))) =
      trace k V q := by
  rw [Finset.sum_comm,trace_eq_matrix_trace k b,Matrix.trace]
  apply Finset.sum_congr rfl
  intro j _
  calc
    _ = P.B (q (P.inverseBasis b j)) (q (b j)) := by
      have ht := DFunLike.congr_fun (P.reconstruction b q) (P.inverseBasis b j)
      rw [LinearMap.sum_apply] at ht
      rw [← ht]
      simp only [tensor,smulRight_apply,map_sum,map_smul,LinearMap.sum_apply,
        LinearMap.smul_apply,smul_eq_mul]
    _ = P.B (P.inverseBasis b j) (q (b j)) := by
      have hh := P.adj_apply q (P.inverseBasis b j) (q (b j))
      rw [hq,← mul_apply_eq_comp,e.eq] at hh
      exact hh
    _ = _ := by rw [inverseBasis_apply,Matrix.diag_apply,toMatrix_apply]

end Pairing

/-- Künneth compatibility of the lower and upper tensors in cohomology. -/
structure TensorTest (P : Pairing k V) (E : Type*) [AddCommGroup E] [Module k E] where
  low : End k V →ₗ[k] E
  high : End k V →ₗ[k] E
  degree : E →ₗ[k] E →ₗ[k] k
  test : ∀ x y a b, degree (low (P.tensor x y)) (high (P.tensor a b)) =
    P.σ * (P.B x a * P.B y b)

theorem TensorTest.square [FiniteDimensional k V] (D : TensorTest P E) (q : End k V)
    (hq : P.adj q = q) (e : IsIdempotentElem q) :
    D.degree (D.low q) (D.high q) = P.σ * (finrank k (range q) : k) := by
  let b := finBasis k V
  have he := P.reconstruction b q
  calc
    _ = D.degree (D.low (∑ i, P.tensor (P.inverseBasis b i) (q (b i))))
          (D.high (∑ i, P.tensor (P.inverseBasis b i) (q (b i)))) := by rw [he]
    _ = P.σ * trace k V q := by
      rw [← P.contraction b q hq e]
      simp only [map_sum,LinearMap.sum_apply,D.test,Finset.mul_sum]
      rw [Finset.sum_comm]
    _ = _ := by rw [e.isProj_range.trace]

end Nilsson.CycleRank
