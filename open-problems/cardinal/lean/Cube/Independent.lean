import Cube.Ray

/-! Shattered sets of a hyperplane arrangement and bases of its flats. -/

namespace Cube

open Finset Submodule Module
open scoped Classical

noncomputable section

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]

def independent (V : Finset E) : Finset (Finset E) :=
  V.powerset.filter fun A => LinearIndepOn ℝ id (A : Set E)

variable {V A B R : Finset E} {h : Form E}

omit [DecidableEq E] in
@[simp] theorem mem_independent :
    A ∈ independent V ↔ A ⊆ V ∧ LinearIndepOn ℝ id (A : Set E) := by
  simp [independent]

theorem shattered_independent (ha : (chambers V).Shatters A) : A ∈ independent V := by
  obtain ⟨S, hs, hsub⟩ := ha.exists_superset
  have hav := hsub.trans (mem_chambers.mp hs).1
  refine mem_independent.mpr ⟨hav, linearIndepOn_finset_iff.mpr ?_⟩
  intro f hf
  obtain ⟨T, ht, he⟩ := ha (filter_subset (fun x => 0 < f x) A)
  obtain ⟨_, g, hg⟩ := mem_chambers.mp ht
  have ha' (x : E) (hx : x ∈ A) : 0 ≤ f x * g x ∧ g x ≠ 0 := by
    have hsign : x ∈ T ↔ 0 < f x := by
      simpa [hx] using
        (show x ∈ A ∩ T ↔ x ∈ A.filter (fun y => 0 < f y) by rw [he])
    have hg' := hg x (hav hx)
    by_cases h : x ∈ T
    · have hpos : 0 < g x := by simpa [side, h] using hg'
      exact ⟨mul_nonneg (hsign.mp h).le hpos.le, hpos.ne'⟩
    · have hneg : g x < 0 := by simpa [side, h] using hg'
      exact ⟨mul_nonneg_of_nonpos_of_nonpos (not_lt.mp (mt hsign.mpr h)) hneg.le, hneg.ne⟩
  have hsum : ∑ x ∈ A, f x * g x = 0 := by
    simpa [map_sum, map_smul] using congrArg g hf
  intro x hx
  have hprod := (sum_eq_zero_iff_of_nonneg (fun z hz => (ha' z hz).1)).mp hsum x hx
  exact (mul_eq_zero.mp hprod).resolve_right (ha' x hx).2

/-- An application of the Sauer--Shelah shattering bound. -/
theorem chamber_count (V : Finset E) : (chambers V).card ≤ (independent V).card :=
  (card_le_card_shatterer (𝒜 := chambers V)).trans
    (card_le_card fun _ h => shattered_independent (mem_shatterer.mp h))

variable [FiniteDimensional ℝ E]

omit [DecidableEq E] in
theorem independent_card (ha : LinearIndepOn ℝ id (A : Set E)) : A.card ≤ finrank ℝ E := by
  simpa using ha.linearIndependent.fintype_card_le_finrank

omit [FiniteDimensional ℝ E] [DecidableEq E] in
theorem basis_card (ha : LinearIndepOn ℝ id (A : Set E)) (hs : span ℝ (A : Set E) = ⊤) :
    A.card = finrank ℝ E := by
  have hr : Set.range (fun x : (A : Set E) => id (x : E)) = (A : Set E) := by
    ext x
    exact ⟨fun ⟨y, he⟩ => he ▸ y.property, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
  let b := Basis.mk ha.linearIndependent (by rw [hr, hs])
  simpa using (finrank_eq_card_basis b).symm

omit [FiniteDimensional ℝ E] in
/-- Every independent subset inside a flat extends to a set of codimension one
which determines that flat inside the original arrangement. -/
theorem Ray.extend (hh : Ray V B h) (ha : A ∈ independent B) :
    ∃ R ∈ V.powersetCard (finrank ℝ E - 1), A ⊆ R ∧ closure V R = B := by
  obtain ⟨hab, hai⟩ := mem_independent.mp ha
  obtain ⟨U, hub, hau, hbu, hui⟩ := exists_linearIndepOn_id_extension hai (coe_subset.mpr hab)
  have hfin := B.finite_toSet.subset hub
  let R := hfin.toFinset
  have hr : (R : Set E) = U := hfin.coe_toFinset
  have hrb : R ⊆ B := coe_subset.mp (hr.symm ▸ hub)
  have har : A ⊆ R := coe_subset.mp (hr.symm ▸ hau)
  have hri : LinearIndepOn ℝ id (R : Set E) := by rw [hr]; exact hui
  have hs : span ℝ (R : Set E) = span ℝ (B : Set E) := by
    rw [hr]
    exact le_antisymm (span_mono hub) (span_le.mpr hbu)
  have hk : span ℝ (R : Set E) ≤ LinearMap.ker h := by
    rw [hs]
    exact span_le.mpr fun _ hz => hh.of_mem hz
  obtain ⟨x, hx, hn⟩ := hh.outside
  have hxr : x ∉ R := fun he => hn (hrb he)
  have hxs : x ∉ span ℝ (R : Set E) := fun he => hh.of_outside hx hn (hk he)
  have hfull : span ℝ (↑(insert x R) : Set E) = ⊤ := by
    rw [coe_insert, Submodule.span_insert, hs, ← Submodule.span_insert, ← coe_insert]
    exact hh.span_insert x hx hn
  have hcard := basis_card (by rw [coe_insert]; exact hri.id_insert hxs) hfull
  rw [card_insert_of_notMem hxr] at hcard
  refine ⟨R, mem_powersetCard.mpr ⟨hrb.trans hh.subset, by omega⟩, har, ?_⟩
  ext z
  constructor
  · intro hz
    obtain ⟨hzv, hzr⟩ := mem_closure.mp hz
    rw [hh.tie]
    exact mem_ties.mpr ⟨hzv, hk hzr⟩
  · intro hz
    exact mem_closure.mpr ⟨hh.subset hz, by rw [hr]; exact hbu hz⟩

end
end Cube
