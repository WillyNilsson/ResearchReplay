module

public import Mathlib.RingTheory.Trace.Basic

/-! # The conjugate-circle test by trace duality -/

@[expose] public section
noncomputable section
namespace Nilsson.FourMain

open Module Finset
open scoped Classical

variable {k F K J : Type*} [Field k] [Field F] [Field K]
  [Algebra k F] [Algebra k K] [FiniteDimensional k F] [Algebra.IsSeparable k F]
  [IsAlgClosed K]

/-- Lemma galois over any finite separable coefficient field F.
The coordinates J are in a rational tensor (or morphism) basis.
C is the subspace cut out by the Hodge circle over K, H the
ground-field Hodge subspace. -/
theorem galois (C : Submodule K (J → K)) (H : Submodule k (J → k))
    (rational : ∀ y, (fun j => algebraMap k K (y j)) ∈ C → y ∈ H)
    (x : J → F) (conjugates : ∀ σ : F →ₐ[k] K, (fun j => σ (x j)) ∈ C) :
    x ∈ Submodule.span F ((fun y : J → k => fun j => algebraMap k F (y j)) '' (H : Set _)) := by
  let b := finBasis k F
  let y (i : Fin (finrank k F)) (j : J) := b.traceDual.repr (x j) i
  have hy (i) : y i ∈ H := by
    apply rational
    have e : (fun j => algebraMap k K (y i j)) =
        ∑ σ : F →ₐ[k] K, σ (b i) • (fun j => σ (x j)) := by
      ext j
      change algebraMap k K (b.traceDual.repr (x j) i) = _
      rw [b.traceDual_repr_apply,Algebra.traceForm_apply,trace_eq_sum_embeddings]
      simp [Finset.sum_apply,mul_comm]
    rw [e]
    exact C.sum_mem fun σ _ => C.smul_mem _ (conjugates σ)
  have he : x = ∑ i, b.traceDual i • (fun j => algebraMap k F (y i j)) := by
    ext j
    rw [Finset.sum_apply]
    have h := b.traceDual.sum_repr (x j)
    simpa [y,Algebra.smul_def,mul_comm] using h.symm
  rw [he]
  exact Submodule.sum_mem _ (fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨y i,hy i,rfl⟩))

end Nilsson.FourMain

#print axioms Nilsson.FourMain.galois
