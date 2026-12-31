module

public import Nilsson.ShaKummerOrbit
import Mathlib.Tactic.Ring

/-! Eigenvectors and the trace pairing after scalar extension. -/

@[expose] public section
noncomputable section
namespace Nilsson.ShaBase.Pencil
open Matrix Algebra Module Finset
open scoped Classical

variable {k B C : Type*} [Field k] [Field B] [Field C] [Algebra k B] [Algebra k C]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι k B)

def coord (f : B →ₐ[k] C) (z : ι → C) : C := ∑ i, f (b i) * z i

theorem coord_mul (f : B →ₐ[k] C) (z : ι → C) (β : B) :
    coord b f ((leftMulMatrix b β).map (algebraMap k C) *ᵥ z) = f β * coord b f z := by
  have he (j : ι) :
      ∑ i, f (b i) * algebraMap k C (leftMulMatrix b β i j) = f β * f (b j) := by
    have hh := congrArg f (b.sum_repr (β * b j))
    simp only [map_sum,Algebra.smul_def,map_mul,f.commutes] at hh
    simp_rw [leftMulMatrix_eq_repr_mul,mul_comm (f (b _))]
    exact hh
  unfold coord
  simp only [mulVec,dotProduct,mul_sum,Matrix.map_apply]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  simp_rw [← mul_assoc,← sum_mul,he]

omit [DecidableEq ι] in
theorem coord_smul (f : B →ₐ[k] C) (z : ι → C) (c : C) :
    coord b f (c • z) = c * coord b f z := by
  unfold coord
  simp only [Pi.smul_apply,smul_eq_mul,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

variable (p : PowerBasis k B)

theorem supported (f : B →ₐ[k] C) (z : Fin p.dim → C)
    (eig : (leftMulMatrix p.basis p.gen).map (algebraMap k C) *ᵥ z = f p.gen • z)
    (σ : B →ₐ[k] C) (hσ : σ ≠ f) : coord p.basis σ z = 0 := by
  have he := coord_mul p.basis σ z p.gen
  rw [eig,coord_smul] at he
  exact by_contra fun hn => hσ (p.algHom_ext (mul_right_cancel₀ hn he.symm))

variable [FiniteDimensional k B] [Algebra.IsSeparable k B]

theorem row [IsAlgClosed C] (z : ι → C) (β : B) (i : ι) :
    ((twisted b β).map (algebraMap k C) *ᵥ z) i =
      ∑ σ : B →ₐ[k] C, σ β * σ (b i) * coord b σ z := by
  simp only [mulVec,dotProduct,Matrix.map_apply,twisted_apply,trace_eq_sum_embeddings,
    sum_mul,map_mul,coord,mul_sum]
  rw [sum_comm]
  simp only [mul_assoc]

theorem row_eigen [IsAlgClosed C] (f : B →ₐ[k] C) (z : Fin p.dim → C)
    (eig : (leftMulMatrix p.basis p.gen).map (algebraMap k C) *ᵥ z = f p.gen • z)
    (β : B) (i : Fin p.dim) :
    ((twisted p.basis β).map (algebraMap k C) *ᵥ z) i =
      f β * f (p.basis i) * coord p.basis f z := by
  rw [row,sum_eq_single f]
  · intro σ _ hσ
    rw [supported p f z eig σ hσ,mul_zero]
  simp

end Nilsson.ShaBase.Pencil
end
