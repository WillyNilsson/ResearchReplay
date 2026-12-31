module

public import Nilsson.Ramsey

/-! Transfer from simultaneous ranks on the control space in Lemma 13
to binary linear combinations on the parameter space in Lemma 15. -/
@[expose] public section
noncomputable section
namespace Nilsson.Obstruction
open scoped Classical

variable {I : Type*} (D W : I → Type*) [∀ i, LinearOrder (D i)]
  [∀ i, AddCommGroup (W i)] [∀ i, Module F (W i)]

/-- Distinct chosen entries remain high-rank under every nonzero
binary combination whenever their forms pull back to those entries. -/
theorem transfer_rank (b : Output W) (v : ∀ i, D i → W i) (r : ℕ)
    (hg : ∀ s : Pattern D, r < rk (cut (combination D W b s v) (allowed D W v)))
    {C B : Type*} [Fintype C] [AddCommGroup B] [Module F B] [FiniteDimensional F B]
    (e : C ↪ Entry D) (A : C → Form F B) (f : ↥(allowed D W v) →ₗ[F] B)
    (h : ∀ p x y, A p (f x) (f y) =
      b (e p).1 x.val y.val (v (e p).1 (e p).2.val.1) (v (e p).1 (e p).2.val.2))
    (a : C → F) (ha : a ≠ 0) : r < rk (∑ i, a i • A i) := by
  let t := Finset.univ.filter (fun i => a i ≠ 0)
  have ht : t.Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let s : Pattern D := ⟨t.map e, ht.map⟩
  have he : (∑ i, a i • A i) = ∑ i ∈ t, A i := by
    rw [← Finset.sum_subset (Finset.subset_univ t)
      (f := fun i => a i • A i) (by
        intro i hi hn
        have h0 : a i = 0 := by
          by_contra hne
          exact hn (Finset.mem_filter.mpr ⟨hi,hne⟩)
        rw [h0, zero_smul])]
    refine Finset.sum_congr rfl fun i hi => ?_
    have h1 : ∀ x : F, x ≠ 0 → x = 1 := by decide
    rw [h1 _ (Finset.mem_filter.mp hi).2, one_smul]
  apply lt_of_lt_of_le _ (pull_rank _ f)
  have eq : (∑ i, a i • A i).compl₁₂ f f =
      cut (combination D W b s v) (allowed D W v) := by
    rw [he]
    ext x y
    change (∑ i ∈ t, A i) (f x) (f y) = combination D W b s v x.val y.val
    simp only [combination, s, Finset.sum_map, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun i _ => h i x y
  rw [eq]
  exact hg s

end Nilsson.Obstruction

#print axioms Nilsson.Obstruction.transfer_rank
