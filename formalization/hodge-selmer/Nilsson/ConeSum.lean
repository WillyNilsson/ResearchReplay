module

public import Nilsson.ConeFiber
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators

/-! Reindex the Fourier sum by the vector parameters.
The reindexing multiplicity also applies at the zero matrix. -/

@[expose] public section
noncomputable section
namespace Nilsson.Cone
open Matrix Module Finset
open scoped Classical

variable {k ι : Type*} [Field k] [Fintype k] [Fintype ι]

def coordinates : Parameters k ι ≃ Points k ι × kˣ :=
  (Equiv.sigmaFiberEquiv point).symm.trans (Equiv.sigmaEquivProdOfEquiv fun A => (fiber A).some)

omit [Fintype k] in
theorem coordinates_fst (u : Parameters k ι) : (coordinates u).1 = point u := rfl

theorem point_count :
    Fintype.card (Points k ι) = Fintype.card (ι → k) := by
  have he := Fintype.card_congr (coordinates (k := k) (ι := ι))
  unfold Parameters at he
  rw [Fintype.card_prod,Fintype.card_prod,mul_comm (Fintype.card kˣ)] at he
  exact Nat.eq_of_mul_eq_mul_right Fintype.card_pos he.symm

theorem sum_points {M : Type*} [AddCommMonoid M] (f : Matrix ι ι k → M) :
    ∑ t : kˣ, ∑ x : ι → k, f ((t : k) • vecMulVec x x) =
      Fintype.card kˣ • (∑ A : Points k ι, f A.val) := by
  have hh := Equiv.sum_comp (coordinates (k := k) (ι := ι)) (fun p => f p.1.val)
  simp only [coordinates_fst] at hh
  rw [Fintype.sum_prod_type (fun p : Points k ι × kˣ => f p.1.val)] at hh
  simp only [sum_const,card_univ,← smul_sum] at hh
  rw [← hh]
  exact (Fintype.sum_prod_type (fun u : Parameters k ι => f (point u).val)).symm

end Nilsson.Cone
end
