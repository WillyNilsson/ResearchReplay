module

public import Nilsson.FourMainDiagonal
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Basic.Complex.BigOperators

/-! # The real-place calculation for an opposite Hermitian form -/

@[expose] public section
noncomputable section
namespace Nilsson.FourMain

open Module Finset
open scoped ComplexConjugate Classical

variable {F V J : Type*} [Field F] [Algebra ℚ F]
    [AddCommGroup V] [Module ℚ V] [Module F V] [IsScalarTower ℚ F V]
    [FiniteDimensional ℚ F] [Algebra.IsSeparable ℚ F]

namespace Polarized
variable (P : Polarized ℚ F V)

theorem diagonal_formula {ι : Type*} [Fintype ι] (e : Basis ι F V)
    (orth : ∀ i j, i ≠ j → P.herm (e i) (e j) = 0) (v w : V) :
    P.herm v w = ∑ i, P.herm (e i) (e i) * e.repr v i * P.c (e.repr w i) := by
  have he (x : V) (i) : P.herm x (e i) = e.repr x i * P.herm (e i) (e i) := by
    change P.functional (e i) x = _
    conv_lhs => rw [← e.sum_repr x]
    rw [map_sum,sum_eq_single i]
    · rw [map_smul]; rfl
    · intro j _ hj
      rw [map_smul,show P.functional (e i) (e j) = 0 from orth j i hj,smul_zero]
    · exact fun h => (h (mem_univ i)).elim
  rw [P.symmetry w v]
  change P.c (P.functional v w) = _
  conv_lhs => rw [← e.sum_repr w]
  rw [map_sum,map_sum]
  apply sum_congr rfl
  intro i _
  rw [map_smul]
  change P.c (e.repr w i * P.herm (e i) v) = _
  rw [map_mul,P.symmetry v (e i),P.invol,he]
  ring

/-- A list of representatives for all conjugate embedding pairs. -/
structure Places (P : Polarized ℚ F V) (J : Type*) where
  all : J × Bool ≃ (F →ₐ[ℚ] ℂ)
  mate : ∀ j x, all (j,false) x = conj (all (j,true) x)
  bar : ∀ j x, all (j,true) (P.c x) = conj (all (j,true) x)

namespace Places
variable {P} (S : P.Places J)

def σ (j : J) : F →ₐ[ℚ] ℂ := S.all (j,true)

theorem pairs [Fintype J] (x : F) :
    (Algebra.trace ℚ F x : ℝ) = ∑ j, 2 * (S.σ j x).re := by
  have he := trace_eq_sum_embeddings ℂ (K := ℚ) (x := x)
  rw [← Equiv.sum_comp S.all,Fintype.sum_prod_type] at he
  have h := congrArg Complex.re he
  simpa [Complex.re_sum,Fintype.sum_bool,S.mate,σ,two_mul] using h

variable {ι : Type*}

def coeff (e : Basis ι F V) (p : J × ι) : ℂ :=
  S.σ p.1 (-P.δ * P.herm (e p.2) (e p.2))

def coord (e : Basis ι F V) (v : V) (p : J × ι) : ℂ :=
  S.σ p.1 (e.repr v p.2)

theorem imag (e : Basis ι F V) (p : J × ι) : conj (S.coeff e p) = -S.coeff e p := by
  have he : P.c (P.herm (e p.2) (e p.2)) = P.herm (e p.2) (e p.2) :=
    (P.symmetry _ _).symm
  unfold coeff σ
  rw [← S.bar,map_mul,map_neg,P.imag,he,neg_neg]
  simp

/-- On rational vectors the real-place formula is exactly the
negative of the original polarization. -/
theorem companion_trace [Fintype ι] [Fintype J] (e : Basis ι F V)
    (orth : ∀ i j, i ≠ j → P.herm (e i) (e j) = 0) (v w : V) :
    -(P.ψ v w : ℝ) = ∑ p, 2 *
      (S.coeff e p * S.coord e v p * conj (S.coord e w p)).re := by
  have he : P.ψ v w = Algebra.trace ℚ F (P.δ * P.herm v w) := by
    simpa using (P.trace 1 v w).symm
  rw [he,← Rat.cast_neg,← map_neg,← neg_mul,S.pairs,
    P.diagonal_formula e orth,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro j _
  rw [Finset.mul_sum,map_sum,Complex.re_sum,Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [coeff,coord,σ,map_mul,S.bar]
  ring_nf

end Places
end Polarized
end Nilsson.FourMain

#print axioms Nilsson.FourMain.Polarized.diagonal_formula
#print axioms Nilsson.FourMain.Polarized.Places.pairs
#print axioms Nilsson.FourMain.Polarized.Places.companion_trace
