module

public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! A polynomial with coefficients in a possibly nonreduced algebra
over an infinite field vanishes if it does so on all ground-field rows. -/
@[expose] public section
noncomputable section
namespace Nilsson.Recognition
open MvPolynomial Module

variable {K A B J : Type*} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B]

def component (p : MvPolynomial J A) (l : Dual K A) : MvPolynomial J K :=
  ∑ m ∈ p.support, monomial m (l (p.coeff m))

theorem coeff_component (p : MvPolynomial J A) (l : Dual K A) (m : J →₀ ℕ) :
    (component p l).coeff m = l (p.coeff m) := by
  classical
  rw [component,coeff_sum]
  simp only [coeff_monomial,Finset.sum_ite_eq']
  split
  · rfl
  · rename_i h
    rw [notMem_support_iff.mp h,map_zero]

theorem eval_component (p : MvPolynomial J A) (l : Dual K A) (x : J → K) :
    eval x (component p l) = l (eval (algebraMap K A ∘ x) p) := by
  rw [component,map_sum,eval_eq (algebraMap K A ∘ x),map_sum]
  refine Finset.sum_congr rfl ?_
  intro m _
  rw [eval_monomial]
  change l (p.coeff m) * ∏ i ∈ m.support, x i ^ m i =
    l (p.coeff m * ∏ i ∈ m.support, algebraMap K A (x i) ^ m i)
  simp only [← map_pow,← map_prod]
  rw [mul_comm (p.coeff m),← Algebra.smul_def,map_smul,smul_eq_mul,mul_comm]

theorem scalar_test [Infinite K] (p : MvPolynomial J A)
    (h : ∀ x : J → K, eval (algebraMap K A ∘ x) p = 0) : p = 0 := by
  ext m
  change p.coeff m = 0
  apply (Module.forall_dual_apply_eq_zero_iff K _).mp
  intro l
  have he : component p l = 0 := by
    apply MvPolynomial.funext
    intro x
    rw [eval_component,h,map_zero,map_zero]
  rw [← coeff_component,he]
  rfl

end Nilsson.Recognition

