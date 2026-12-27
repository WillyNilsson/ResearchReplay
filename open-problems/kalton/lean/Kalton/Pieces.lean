import Kalton.Masks

/-!
# The closed subspace belonging to a set of blocks

Each such subspace is the intersection of the kernels outside the set,
and finite sums of blocks inside the set are dense in it. The two
descriptions are useful for opposite inequalities.
-/
noncomputable section
open Set Topology Filter Metric

namespace Kalton.Bands
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (B : Bands E)

def space (A : Set B.I) : Submodule ℝ E where
  carrier := {x | ∀ k ∉ A, B.p k x = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy k hk
    rw [map_add, hx _ hk, hy _ hk, add_zero]
  smul_mem' := by
    intro c x hx k hk
    rw [map_smul,hx _ hk,smul_zero]

theorem mem_space {A : Set B.I} {x : E} : x ∈ B.space A ↔ ∀ k ∉ A, B.p k x = 0 := Iff.rfl

theorem space_mono {A D : Set B.I} (h : A ⊆ D) : B.space A ≤ B.space D :=
  fun _ hx i hi ↦ hx i (fun ha ↦ hi (h ha))

theorem zero_if_all (x : E) (h : ∀ i, B.p i x = 0) : x = 0 := by
  obtain ⟨f,hf⟩ := norming x
  apply norm_eq_zero.mp
  rw [← hf]
  exact B.strong x (ev f) (fun i ↦ Or.inl (h i))

theorem space_empty (x : E) (h : x ∈ B.space ∅) : x = 0 :=
  B.zero_if_all x (fun i ↦ h i (notMem_empty i))

theorem space_finite {A : Set B.I} (h : A.Finite) : FiniteDimensional ℝ (B.space A) := by
  induction A, h using Set.Finite.induction_on with
  | empty =>
    apply Submodule.finiteDimensional_of_le (S₂ := (⊥ : Submodule ℝ E))
    exact fun x hx ↦ B.space_empty x hx
  | @insert k s _ _ ih =>
    letI := B.small k
    letI := ih
    apply Submodule.finiteDimensional_of_le (S₂ := imL (B.p k) ⊔ B.space s)
    intro x hx
    have hu : x - B.p k x ∈ B.space s := by
      intro i hi
      rw [map_sub]
      by_cases he : i = k
      · subst i
        rw [B.proj,sub_self]
      rw [hx i (by simp [he,hi]), B.orth i k he,sub_zero]
    exact Submodule.mem_sup.mpr ⟨_,⟨x,rfl⟩,_,hu,add_sub_cancel _ _⟩

def finitely (A : Set B.I) : Submodule ℝ E where
  carrier := {x | ∃ D : Set B.I, D.Finite ∧ D ⊆ A ∧ x ∈ B.space D}
  zero_mem' := ⟨∅,finite_empty,empty_subset _,(B.space _).zero_mem⟩
  add_mem' := by
    rintro x y ⟨D,hD,hDx,hx⟩ ⟨F,hF,hFy,hy⟩
    exact ⟨D ∪ F,hD.union hF,union_subset hDx hFy,(B.space _).add_mem
      (B.space_mono subset_union_left hx) (B.space_mono subset_union_right hy)⟩
  smul_mem' := by
    rintro c x ⟨D,hD,hDx,hx⟩
    exact ⟨D,hD,hDx,(B.space _).smul_mem _ hx⟩

theorem dense_finitely {A : Set B.I} {x : E} (hx : x ∈ B.space A) :
    x ∈ closure (B.finitely A : Set E) := by
  by_contra hn
  obtain ⟨g,b,hg,hb⟩ := geometric_hahn_banach_closed_point
    (B.finitely A).convex.closure isClosed_closure hn
  have hp : 0 < b := by simpa using hg _ (subset_closure (B.finitely A).zero_mem)
  have he : g x = 0 := by
    apply B.strong
    intro k
    by_cases hk : k ∈ A
    · right
      intro y
      have hy : B.p k y ∈ B.finitely A :=
        ⟨{k},finite_singleton _,singleton_subset_iff.mpr hk,
          fun j hj ↦ B.orth j k (fun h ↦ hj (mem_singleton_iff.mpr h)) y⟩
      by_contra hne
      have ht := hg _ (subset_closure ((B.finitely A).smul_mem (b / g (B.p k y)) hy))
      rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hne] at ht
      exact lt_irrefl _ ht
    · exact Or.inl (hx k hk)
  linarith

theorem approx {A : Set B.I} {x : E} (hx : x ∈ B.space A) {ε : ℝ} (he : 0 < ε) :
    ∃ (D : Set B.I) (z : E), D.Finite ∧ D ⊆ A ∧ z ∈ B.space D ∧ ‖x - z‖ < ε := by
  obtain ⟨z,⟨D,hD,hs,hz⟩,hc⟩ := Metric.mem_closure_iff.mp (B.dense_finitely hx) ε he
  exact ⟨D,z,hD,hs,hz,by rwa [dist_eq_norm] at hc⟩

theorem finite_limit {I : Type*} (U : Ultrafilter I) {A : Set B.I} (ha : A.Finite)
    {f : I → E} (hf : ∀ i, f i ∈ B.space A) {M : ℝ} (hM : ∀ i, ‖f i‖ ≤ M) :
    ∃ x ∈ B.space A, Tendsto f U (𝓝 x) := by
  letI := B.space_finite ha
  letI := FiniteDimensional.proper ℝ (B.space A)
  let g : I → B.space A := fun i ↦ ⟨f i,hf i⟩
  have hb (i : I) : g i ∈ closedBall (0 : B.space A) M := by
    rw [mem_closedBall,dist_zero_right]; exact hM i
  obtain ⟨z,_,hz⟩ := (isCompact_closedBall (0 : B.space A) M).ultrafilter_le_nhds
    (U.map g) (le_principal_iff.mpr (Filter.mem_map.mpr (mem_of_superset univ_mem (fun i _ ↦ hb i))))
  have hg : Tendsto g U (𝓝 z) := hz
  exact ⟨z.val,z.property,(continuous_subtype_val.tendsto z).comp hg⟩

end Kalton.Bands
