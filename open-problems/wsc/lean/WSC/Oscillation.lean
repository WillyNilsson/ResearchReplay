import WSC.Chunks
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Cauchy

/-!
# Simultaneously small charge for a compact family of Cauchy sequences

If a closed set of tests fails the desired conclusion, then after each
cutoff a closed subset forcing a common oscillation interval still fails.
Nested compactness contradicts the Cauchy property of a single test.
-/
noncomputable section
open Set Filter
namespace WSC
variable {A : Type*} [TopologicalSpace A] {F : A → ℕ → ℝ} {K : Set A} {η : ℝ}

theorem part_closed (hf : ∀ i, Continuous fun a ↦ F a i) (hK : IsClosed K) (b t : ℕ) :
    IsClosed (part F η K b t) := by
  have he : part F η K b t = K ∩
      ⋃ i ∈ Ioc b t, ⋃ j ∈ Ioc b t, {a | η ≤ |F a i - F a j|} := by
    ext a
    simp only [part,Osc, mem_inter_iff,mem_setOf_eq, mem_iUnion, exists_prop]
  rw [he]
  refine hK.inter ((finite_Ioc b t).isClosed_biUnion (fun i _ ↦
    (finite_Ioc b t).isClosed_biUnion (fun j _ ↦ ?_)))
  exact isClosed_le continuous_const ((hf i).sub (hf j)).abs

theorem bad_next (hf : ∀ i, Continuous fun a ↦ F a i) (hK : IsClosed K)
    (h : ¬Good F η K) (b : ℕ) : ∃ L : Set A, IsClosed L ∧ ¬Good F η L ∧ L ⊆ K ∧
      ∀ a ∈ L, ∃ t, Osc (F a) η b t := by
  have hh : ¬∀ t, Good F η (part F η K b t) := fun h' ↦ h (good_step h')
  obtain ⟨t,ht⟩ := not_forall.mp hh
  exact ⟨_,part_closed hf hK b t,ht,fun _ ha ↦ ha.1,fun _ ha ↦ ⟨t,ha.2⟩⟩

theorem all_good [CompactSpace A] (hf : ∀ i, Continuous fun a ↦ F a i)
    (hc : ∀ a, CauchySeq (F a)) (hη : 0 < η) : Good F η univ := by
  by_contra hn
  let B := {K : Set A // IsClosed K ∧ ¬Good F η K}
  have HH (n : ℕ) (s : B) : ∃ y : B, y.val ⊆ s.val ∧ ∀ a ∈ y.val, ∃ t, Osc (F a) η n t := by
    obtain ⟨L,hl,hb,hs,hh⟩ := bad_next hf s.property.1 s.property.2 n
    exact ⟨⟨L,hl,hb⟩,hs,hh⟩
  choose g hg using HH
  let s : ℕ → B := Nat.rec ⟨univ,isClosed_univ,hn⟩ g
  have he (n : ℕ) : (s n).val.Nonempty := by
    by_contra h
    apply (s n).property.2
    rw [Set.not_nonempty_iff_eq_empty.mp h]
    exact good_empty _ _
  obtain ⟨a,ha⟩ :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed (fun n ↦ (s n).val)
      (fun i ↦ (hg i (s i)).1) he (s 0).property.1.isCompact (fun n ↦ (s n).property.1)
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp (hc a) η hη
  obtain ⟨t,i,hi,j,hj,hij⟩ := (hg N (s N)).2 a (mem_iInter.mp ha (N+1))
  have h := hN i hi.1.le j hj.1.le
  rw [Real.dist_eq] at h
  exact h.not_ge hij

end WSC
