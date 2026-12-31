module

public import Nilsson.ZariskiGroup
public import Mathlib.LinearAlgebra.TensorProduct.Map

/-! Fixed tensors for a family, its generated group, and its polynomial
closure agree for every polynomial representation. -/
@[expose] public section
noncomputable section
namespace Nilsson.MatrixClosure
open Module LinearMap
open scoped TensorProduct

variable {K V W M : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [AddCommGroup M] [Module K M]

variable (ρ : GL K V →* GL K W) (τ : GL K V →* GL K M)

def PolynomialAction : Prop :=
  ∀ x : W, ∀ l : Dual K W, (fun u => l (ρ u x)) ∈ poly K V

theorem standard : PolynomialAction (MonoidHom.id (GL K V)) := entry_mem

def tensorAction : GL K V →* GL K (W ⊗[K] M) where
  toFun u := TensorProduct.congr (ρ u) (τ u)
  map_one' := by rw [ρ.map_one,τ.map_one]; exact TensorProduct.congr_refl_refl
  map_mul' u v := by rw [ρ.map_mul,τ.map_mul]; exact TensorProduct.congr_mul _ _ _ _

theorem tensor_polynomial [FiniteDimensional K W]
    (hρ : PolynomialAction ρ) (hτ : PolynomialAction τ) :
    PolynomialAction (tensorAction ρ τ) := by
  intro z l
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    let b := finBasis K W
    let d (i) := l.comp (TensorProduct.mk K W M (b i))
    have he : (fun u => l (tensorAction ρ τ u (x ⊗ₜ[K] y))) =
        ∑ i, (fun u => b.coord i (ρ u x)) * (fun u => d i (τ u y)) := by
      funext u
      rw [Finset.sum_apply]
      change l (ρ u x ⊗ₜ[K] τ u y) = _
      let s := l.comp ((TensorProduct.mk K W M).flip (τ u y))
      have e := congrArg s (b.sum_repr (ρ u x))
      simp only [map_sum,map_smul,smul_eq_mul] at e
      exact e.symm
    rw [he]
    exact Subalgebra.sum_mem _ (fun i _ => mul_mem (hρ x (b.coord i)) (hτ y (d i)))
  | add x y hx hy =>
    simp only [map_add]
    exact add_mem hx hy

variable (S : Set (GL K V)) (z : W)

theorem fixes_generated (h : ∀ a ∈ S, ρ a z = z) :
    ∀ a ∈ Subgroup.closure S, ρ a z = z := by
  intro a ha
  induction ha using Subgroup.closure_induction with
  | mem u hu => exact h u hu
  | one => rw [map_one]; rfl
  | mul u v _ _ hu hv => rw [map_mul,mul_apply_eq_comp,hv,hu]
  | inv u _ hu =>
    apply (ρ u).injective
    rw [← mul_apply_eq_comp,← map_mul,mul_inv_cancel,map_one,hu]
    rfl

theorem fixes_closure (hρ : PolynomialAction ρ) (h : ∀ a ∈ S, ρ a z = z)
    (u : GL K V) (hu : Locus (Subgroup.closure S) u) : ρ u z = z := by
  apply separate (K := K)
  intro l
  exact test _ _ hu (hρ z l) ((poly K V).algebraMap_mem (l z))
    (fun v hv => congrArg l (fixes_generated ρ S z h v hv))

end Nilsson.MatrixClosure

