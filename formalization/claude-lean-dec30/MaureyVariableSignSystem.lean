import MaureySignTests

open scoped BigOperators

namespace Maurey

/-- Each legal offset has positive marginal mass, so the outcome type
must have at least as many elements as there are legal offsets. -/
theorem UniformOffsetMarginal.card_le_outcomes {Ω : Type*} [Fintype Ω]
    {law : FiniteLaw Ω} {n : ℕ} {offset : Ω → ℤ}
    (hunif : UniformOffsetMarginal law n offset) (hn : 0 < n) :
    2 * n - 1 ≤ Fintype.card Ω := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsubset : offsets n ⊆ Finset.univ.image offset := by
    intro h hh
    by_contra hmissing
    have hempty : Finset.univ.filter (fun t => offset t = h) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro t ht
      exact hmissing (Finset.mem_image.mpr
        ⟨t, Finset.mem_univ _, (Finset.mem_filter.mp ht).2⟩)
    have hmass := hunif h hh
    rw [hempty, Finset.sum_empty] at hmass
    have hpos : 0 < 1 / (2 * (n : ℝ) - 1) := one_div_pos.mpr (by linarith)
    exact (ne_of_gt hpos) hmass.symm
  calc
    2 * n - 1 = (offsets n).card := (card_offsets n).symm
    _ ≤ (Finset.univ.image offset).card := Finset.card_le_card hsubset
    _ ≤ Fintype.card Ω := Finset.card_image_le

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Bundle the outcome size of the conditional rows with the checked
first-list data. The coefficient dimension is a separate field of the list. -/
structure VariableSignList (E H : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] (label : ℕ) where
  rowOutcomeSize : ℕ
  list : SignList (Fin rowOutcomeSize) E H label

/-- The cardinal restriction is local to the list and each of its sites. -/
theorem VariableSignList.offset_count_le {j : ℕ} (S : VariableSignList E H j)
    (i : Fin S.list.dimension) : 2 * S.list.groupSize i - 1 ≤ S.rowOutcomeSize := by
  have hs := S.list.site_bounds i
  have hn : 0 < S.list.groupSize i := by omega
  simpa only [Fintype.card_fin] using (S.list.uniform_offset i).card_le_outcomes hn

/-- Outer averaging selects a positive-weight list even when the inner
finite spaces differ across the support. -/
theorem exists_variable_sign_list {L : Type*} [Fintype L] {j : ℕ}
    (law : FiniteLaw L) (lists : L → VariableSignList E H j) (A : ℝ)
    (h : law.mean (fun s => (lists s).list.componentSecond A) < 1) :
    ∃ s, 0 < law.weight s ∧ (lists s).list.componentSecond A < 1 :=
  law.exists_pos_weight_lt_of_mean_lt _ h

/-- The candidate lists are global for the comparison bound. Each label
and subspace supplies a finite law supported on candidates of that label.
Individual candidates carry their own conditional outcome size. -/
structure VariableSignSystem (E H : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] where
  bound : ℝ
  one_le_bound : 1 ≤ bound
  candidates : (j : ℕ) → Set (VariableSignList E H j)
  cross_pairing : ∀ i j, i ≠ j → ∀ S ∈ candidates i, ∀ T ∈ candidates j,
    ∀ v, (∀ c, S.list.components bound c v ≤ 1) →
    ∀ w, (∀ c, T.list.components bound c w ≤ 1) →
      |T.list.dual w (S.list.primal v)| ≤ rate (min i j) / 8
  coverage : ∀ j (M : Submodule ℝ E), ¬ FiniteDimensional ℝ M →
    ∃ (m : ℕ) (law : FiniteLaw (Fin m)) (lists : Fin m → VariableSignList E H j),
      law.mean (fun s => (lists s).list.componentSecond bound) < 1 ∧
      ∀ s, 0 < law.weight s →
        lists s ∈ candidates j ∧ ∀ k, ((lists s).list.rows k).direction ∈ M

namespace VariableSignSystem

variable (U : VariableSignSystem E H)

private theorem bound_pos : 0 < U.bound :=
  zero_lt_one.trans_le U.one_le_bound

/-- Use the selected list's own row outcome type to obtain its moment trial. -/
noncomputable def toTrialSystem : TrialSystem E where
  bound := U.bound
  one_le_bound := U.one_le_bound
  trials j := {t | ∃ S ∈ U.candidates j, ∃ h : S.list.componentSecond U.bound < 1,
    t = S.list.toMomentTrial U.bound U.bound_pos h}
  cross_pairing := by
    rintro i j hij _ ⟨S, hS, hsecondS, rfl⟩ _ ⟨T, hT, hsecondT, rfl⟩ v hv w hw
    change |T.list.dual w (S.list.primal v)| ≤ _
    have hv' : S.list.test U.bound v = 1 := hv.1
    have hw' : T.list.test U.bound w = 1 := hw.1
    exact U.cross_pairing i j hij S hS T hT v
      ((maxTest_le_iff _ _ zero_le_one).mp hv'.le) w
      ((maxTest_le_iff _ _ zero_le_one).mp hw'.le)
  in_subspace := by
    intro j M hM
    obtain ⟨m, law, lists, hbudget, hsupport⟩ := U.coverage j M hM
    obtain ⟨s, hs, hsecond⟩ := exists_variable_sign_list law lists U.bound hbudget
    obtain ⟨hlist, hdir⟩ := hsupport s hs
    exact ⟨(lists s).list.toMomentTrial U.bound U.bound_pos hsecond,
      ⟨lists s, hlist, hsecond, rfl⟩, (lists s).list.primal_mem M hdir⟩

include U in
/-- One background norm and one sequence of equivalent norms work
simultaneously for all labels and all infinite-dimensional subspaces. -/
theorem exists_sequential_norms :
    ∃ (L : ℕ → Seminorm ℝ E) (N : Seminorm ℝ E),
      (∀ i, IsEquivalentNorm (L i)) ∧ IsEquivalentNorm N ∧
      (∀ i, L i ≤ N) ∧ (∀ x, N x ≤ ‖x‖) ∧
      ∀ i (M : Submodule ℝ E), ¬ FiniteDimensional ℝ M →
        ∃ x ∈ M, N x = 1 ∧ L i x = 1 ∧ ∀ j, i ≠ j → L j x ≤ rate (min i j) / 2 :=
  U.toTrialSystem.simultaneousTests.exists_sequential_norms

include U in
/-- Arbitrary distortion on the original norm sphere. -/
theorem arbitraryDistortion : ArbitrarilyDistortable E :=
  U.toTrialSystem.arbitraryDistortion

end VariableSignSystem

#print axioms UniformOffsetMarginal.card_le_outcomes
#print axioms VariableSignList.offset_count_le
#print axioms exists_variable_sign_list
#print axioms VariableSignSystem.toTrialSystem
#print axioms VariableSignSystem.exists_sequential_norms
#print axioms VariableSignSystem.arbitraryDistortion

end Maurey
