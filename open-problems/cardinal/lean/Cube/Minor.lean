import Cube.Sperner

/-! A rank-witnessing set of rows and a bound on sparse candidates
determined by those rows. -/

namespace Cube.Table

open Finset Submodule Module
open scoped Classical

noncomputable section

variable {R C : Type*} [Fintype R] [Fintype C]

def act (T : R → Row C) (z : C → ℝ) (i : R) : ℝ := z ⬝ᵥ vector (T i)

def full (T : R → Row C) : Prop := Function.Injective (act T)

def works (T : R → Row C) (z : C → ℝ) : Prop := ∀ i, passes z (T i)

def restrict (T : R → Row C) (B : Finset R) : B → Row C := fun i => T i.val

variable {T : R → Row C} {z u : C → ℝ}

/-- Select a basis of a row family. -/
theorem row_basis {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (v : R → E) : ∃ B : Finset R, B.card ≤ finrank ℝ E ∧
        ∀ i, v i ∈ span ℝ (v '' (B : Set R)) := by
  obtain ⟨A, _, _, hspan, hi⟩ :=
    exists_linearIndepOn_extension (linearIndepOn_empty ℝ v) (Set.empty_subset Set.univ)
  let B := A.toFinset
  have he : (B : Set R) = A := Set.coe_toFinset _
  refine ⟨B, ?_, ?_⟩
  · have hb : LinearIndepOn ℝ v (B : Set R) := he.symm ▸ hi
    simpa using hb.linearIndependent.fintype_card_le_finrank
  · rw [he]
    exact fun i => hspan ⟨i, Set.mem_univ _, rfl⟩

omit [Fintype R] in
theorem agree (v : R → C → ℝ) {B : Finset R}
    (hb : ∀ i, v i ∈ span ℝ (v '' (B : Set R)))
    (he : ∀ i ∈ B, z ⬝ᵥ v i = u ⬝ᵥ v i) (i : R) : z ⬝ᵥ v i = u ⬝ᵥ v i := by
  let L : (C → ℝ) →ₗ[ℝ] ℝ := dotProductBilin ℝ ℝ z - dotProductBilin ℝ ℝ u
  have hk : span ℝ (v '' (B : Set R)) ≤ L.ker := by
    refine span_le.mpr ?_
    rintro _ ⟨j, hj, rfl⟩
    exact sub_eq_zero.mpr (he j hj)
  have := hk (hb i)
  exact sub_eq_zero.mp this

theorem full.minor (ht : full T) (hc : Fintype.card C ≤ Fintype.card R) :
    ∃ B ∈ (univ : Finset R).powersetCard (Fintype.card C), full (restrict T B) := by
  obtain ⟨A, ha, he⟩ := row_basis (fun i => vector (T i))
  rw [finrank_pi] at ha
  obtain ⟨B, hab, hbu, hcard⟩ :=
    exists_subsuperset_card_eq (subset_univ A) ha (by simpa using hc)
  refine ⟨B, mem_powersetCard.mpr ⟨hbu, hcard⟩, ?_⟩
  intro z u hu
  exact ht (funext (agree _ he (fun i hi => congrFun hu ⟨i, hab hi⟩)))

omit [Fintype R] in
theorem collapse {J : Finset C} (hz : supp z ⊆ J) (i : R) :
    (fun j : J => z j.val) ⬝ᵥ (fun j : J => vector (T i) j.val) = act T z i := by
  unfold dotProduct act
  rw [← sum_subtype J (fun _ => Iff.rfl) (fun j => z j * vector (T i) j)]
  exact sum_subset (subset_univ J) (fun j _ hj => by
    have he : z j = 0 := by
      by_contra hn
      exact hj (hz (mem_supp.mpr hn))
    rw [he, zero_mul])

theorem full.support_minor (ht : full T) (J : Finset C) :
    ∃ B : Finset R, B.card ≤ J.card ∧
      ∀ z u, supp z ⊆ J → supp u ⊆ J →
        (∀ i ∈ B, act T z i = act T u i) → z = u := by
  let v (i : R) (j : J) := vector (T i) j.val
  obtain ⟨B, hb, hv⟩ := row_basis v
  rw [finrank_pi, Fintype.card_coe] at hb
  refine ⟨B, hb, fun z u hz hu he => ht (funext fun i => ?_)⟩
  rw [← collapse hz, ← collapse hu]
  refine agree v hv (fun k hk => ?_) i
  exact (collapse hz k).trans ((he k hk).trans (collapse hu k).symm)

variable [DecidableEq R]

def candidates (T : R → Row C) : Finset (C → ℝ) :=
  (univ.image fun b : Row R => Function.invFun (act T) (vector b)).filter (works T)

def bits (T : R → Row C) (z : C → ℝ) : Row R := fun i => decide (act T z i = 1)

omit [Fintype R] [DecidableEq R] in
theorem decode (h : works T z) : vector (bits T z) = act T z := by
  funext i
  have he : act T z i = 1 ∨ act T z i = -1 := h i
  rcases he with he | he <;> norm_num [bits, vector, he]

theorem full.mem_candidates (ht : full T) : z ∈ candidates T ↔ works T z := by
  refine ⟨fun h => (mem_filter.mp h).2, fun h => ?_⟩
  exact mem_filter.mpr ⟨mem_image.mpr ⟨bits T z, mem_univ _, by
    rw [decode h, Function.leftInverse_invFun ht z]⟩, h⟩

theorem candidate_count (T : R → Row C) :
    (candidates T).card ≤ 2 ^ Fintype.card R := by
  have h := (card_filter_le _ (works T)).trans
    (card_image_le (s := univ) (f := fun b : Row R => Function.invFun (act T) (vector b)))
  simpa [candidates] using h

theorem full.candidates_on (ht : full T) (J : Finset C) :
    ((candidates T).filter fun z => supp z ⊆ J).card ≤ 2 ^ J.card := by
  obtain ⟨B, hb, he⟩ := ht.support_minor J
  let f (z : C → ℝ) : B → Bool := fun i => bits T z i.val
  have h : ((candidates T).filter fun z => supp z ⊆ J).card ≤
      (univ : Finset (B → Bool)).card := by
    apply card_le_card_of_injOn f (fun _ _ => mem_univ _)
    intro z hz u hu hf
    obtain ⟨hz', hz⟩ := mem_filter.mp hz
    obtain ⟨hu', hu⟩ := mem_filter.mp hu
    refine he z u hz hu (fun i hi => ?_)
    rw [← decode (ht.mem_candidates.mp hz'), ← decode (ht.mem_candidates.mp hu')]
    have he' : bits T z i = bits T u i := congrFun hf ⟨i, hi⟩
    simp [vector, he']
  simpa using h.trans (by
    simp only [card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_bool]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) hb)

end
end Cube.Table
