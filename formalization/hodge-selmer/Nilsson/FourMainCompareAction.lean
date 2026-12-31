module

public import Nilsson.FourMainGaloisTest
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # The padded tensor argument over the splitting field -/

@[expose] public section
noncomputable section
namespace Nilsson.FourMain

open scoped TensorProduct

variable {k F K Ω J I G M W : Type*} [Field k] [Field F] [Field K] [Field Ω]
  [Algebra k F] [Algebra k K] [Algebra k Ω] [FiniteDimensional k F]
  [Algebra.IsSeparable k F] [IsAlgClosed Ω] [Group G]
  [AddCommGroup M] [Module K M] [AddCommGroup W] [Module K W]

/-- Lemma compare on a concrete tensor space. M is the core, W the
space of CM words, J the rational basis of the ambient tensor space.
The product of eigenlines has a specified nonzero vector. The
stabilizer is required to fix only rational Hodge tensors. -/
theorem compare (C : CM G K I) {m : ℕ} (b : I → ℤ)
    (bound : ∀ i, Allowed m (-b i)) (t : M)
    (u : G →* M ≃ₗ[K] M) (ρ : G →* (J → K) ≃ₗ[K] (J → K))
    (V : Submodule Ω (J → Ω))
    (rational : ∀ g (y : J → k), (fun j => algebraMap k Ω (y j)) ∈ V →
      ρ g (fun j => algebraMap k K (y j)) = fun j => algebraMap k K (y j))
    (v : (Fin m → Rows I) → W) (ne : ∀ r, v r ≠ 0)
    (e : M ⊗[K] W →ₗ[K] (J → K)) (inj : Function.Injective e)
    (action : ∀ r g, ρ g (e (t ⊗ₜ[K] v r)) =
      e ((u g t) ⊗ₜ[K] ((((∏ j, C.line g (r j)):Kˣ):K) • v r)))
    (x : (Fin m → Rows I) → J → F) (τ : F →ₐ[k] K)
    (algebraic : ∀ r, (fun j => τ (x r j)) = e (t ⊗ₜ[K] v r))
    (weight : ∀ r, (∀ i, b i + ∑ j, sign (r j i) = 0) →
      ∀ σ : F →ₐ[k] Ω, (fun j => σ (x r j)) ∈ V)
    {g : G} (hg : C.trivial g) : u g t = t := by
  obtain ⟨r,hr⟩ := completion m b bound
  let U := LinearMap.ker ((ρ g).toLinearMap - LinearMap.id)
  have he := galois_fixed V U (fun y hy => LinearMap.mem_ker.mpr
    (sub_eq_zero.mpr (rational g y hy))) (x r) (weight r hr) τ
  rw [algebraic] at he
  have hh : ρ g (e (t ⊗ₜ[K] v r)) = e (t ⊗ₜ[K] v r) :=
    sub_eq_zero.mp (LinearMap.mem_ker.mp he)
  rw [action] at hh
  have hs : (∏ j, C.line g (r j)) = 1 := by simp [(C.trivial_iff _).mp hg]
  rw [hs,Units.val_one,one_smul] at hh
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one K (ne r)
  have hf := congrArg (fun w => (TensorProduct.rid K M) (l.lTensor M w)) (inj hh)
  simpa [hl] using hf

end Nilsson.FourMain

#print axioms Nilsson.FourMain.compare
