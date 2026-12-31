module

public import Nilsson.ShaEigenMain

/-! A unique local embedding gives exactly one simple residual root
and an eigenline when the reduction is separable. -/

@[expose] public section
noncomputable section
namespace Nilsson.ShaBase.Pencil
open Matrix Polynomial Algebra IsLocalRing
open scoped Classical

theorem vector_of_root {κ ι : Type*} [Field κ] [Fintype ι] [DecidableEq ι]
    (T : Matrix ι ι κ) (t : κ) (ht : T.charpoly.IsRoot t) :
    ∃ z, z ≠ 0 ∧ T *ᵥ z = t • z := by
  rw [IsRoot,Matrix.eval_charpoly,← Matrix.exists_mulVec_eq_zero_iff] at ht
  obtain ⟨z,hz,h⟩ := ht
  have he : Matrix.scalar ι t = t • (1 : Matrix ι ι κ) := by
    exact Algebra.algebraMap_eq_smul_one _
  rw [sub_mulVec,he,smul_mulVec,one_mulVec,sub_eq_zero] at h
  exact ⟨z,hz,h.symm⟩

theorem simple_of_separable {κ : Type*} [Field κ] (g : κ[X]) (hs : g.Separable)
    (t : κ) (ht : g.IsRoot t) : g.derivative.eval t ≠ 0 := by
  have hh : aeval t g = 0 := by rw [coe_aeval_eq_eval]; exact ht
  simpa only [coe_aeval_eq_eval] using hs.aeval_derivative_ne_zero hh

namespace Model
variable {k B R K : Type*} [Field k] [Field B] [Algebra k B]
  [CommRing R] [Field K] [Algebra R K] [Algebra k K] [IsFractionRing R K]
  [HenselianLocalRing R] [IsIntegrallyClosed R]
  {p : PowerBasis k B} {α : B} (M : Model p α R K)

omit [HenselianLocalRing R] in
theorem integral_root (f : B →ₐ[k] K) :
    ∃ a : R, f p.gen = algebraMap R K a ∧ M.T.charpoly.IsRoot a := by
  have h : aeval (f p.gen) M.T.charpoly = 0 := by
    rw [← eval_map_algebraMap,M.polynomial,eval_map_algebraMap,aeval_algHom_apply,
      minpoly.aeval,map_zero]
  have hi : IsIntegral R (f p.gen) := ⟨M.T.charpoly,M.T.charpoly_monic,h⟩
  obtain ⟨a,ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  refine ⟨a,ha.symm,?_⟩
  rw [← ha,aeval_def,eval₂_at_apply] at h
  exact IsFractionRing.injective R K (h.trans (map_zero _).symm)

theorem one_root (sep : (M.T.map (residue R)).charpoly.Separable)
    (f : B →ₐ[k] K) (unique : ∀ f' : B →ₐ[k] K, f' = f) :
    ∃! t, (M.T.map (residue R)).charpoly.IsRoot t := by
  obtain ⟨a,ha,hr⟩ := M.integral_root f
  refine ⟨residue R a,?_,fun t ht => ?_⟩
  · change (M.T.map (residue R)).charpoly.eval (residue R a) = 0
    rw [charpoly_map,eval_map,eval₂_at_apply,hr.eq_zero,map_zero]
  have hs := simple_of_separable _ sep t ht
  rw [charpoly_map] at ht hs
  obtain ⟨b,hb,hbt⟩ := root_lift _ M.T.charpoly_monic t ht hs
  obtain ⟨f',hf',_⟩ := M.embedding b hb
  rw [unique f',ha] at hf'
  exact hbt.symm.trans (congrArg (residue R) (IsFractionRing.injective R K hf'.symm))

end Model
end Nilsson.ShaBase.Pencil
end
