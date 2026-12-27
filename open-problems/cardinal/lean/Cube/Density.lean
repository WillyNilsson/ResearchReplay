import Cube.Independent

/-! Charging independent subsets to dense ones, then to codimension-one sets. -/

namespace Cube

open Finset Submodule Module
open scoped Classical

noncomputable section

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]

/-- Independent subsets of R whose span contains more than t points of V. -/
def dense (V : Finset E) (t : ℕ) (R : Finset E) : Finset (Finset E) :=
  (independent R).filter fun A => t < (closure V A).card

def sparse (V : Finset E) (t : ℕ) (R : Finset E) : Finset (Finset E) :=
  (independent R).filter fun A => ¬ t < (closure V A).card

variable {V A B R : Finset E} {t : ℕ}

omit [DecidableEq E] in
@[simp] theorem mem_dense :
    A ∈ dense V t B ↔ A ∈ independent B ∧ t < (closure V A).card :=
  mem_filter

omit [DecidableEq E] in
@[simp] theorem mem_sparse :
    A ∈ sparse V t B ↔ A ∈ independent B ∧ (closure V A).card ≤ t := by
  simp [sparse]

/-- Count extensions of sparse independent subsets by one vector. -/
theorem count_extensions (hb : B ⊆ V) (t : ℕ) :
    ∑ A ∈ sparse V t B, (B \ closure V A).card ≤ ∑ A ∈ independent B, A.card := by
  rw [← card_sigma, ← card_sigma]
  apply card_le_card_of_surjOn
    (fun p : (Σ _ : Finset E, E) => (⟨p.1.erase p.2, p.2⟩ : Σ _ : Finset E, E))
  rintro ⟨A, x⟩ hp
  obtain ⟨ha, hx⟩ := mem_sigma.mp hp
  obtain ⟨hab, hai⟩ := mem_independent.mp (mem_sparse.mp ha).1
  obtain ⟨hxb, hxn⟩ := mem_sdiff.mp hx
  have hxs : x ∉ span ℝ (A : Set E) :=
    fun h => hxn (mem_closure.mpr ⟨hb hxb, h⟩)
  have hxa : x ∉ A := fun h => hxs (subset_span (show x ∈ (A : Set E) from h))
  refine ⟨⟨insert x A, x⟩, mem_sigma.mpr ⟨?_, mem_insert_self _ _⟩, ?_⟩
  · exact mem_independent.mpr ⟨insert_subset hxb hab, by
      rw [coe_insert]
      exact hai.id_insert hxs⟩
  · simp [erase_insert hxa]

variable [FiniteDimensional ℝ E]

/-- In a rich flat at least half the independent subsets are dense. -/
theorem half_dense (hn : 0 < finrank ℝ E) (hb : B ⊆ V)
    (ht : t + 2 * finrank ℝ E ≤ B.card) :
    (independent B).card ≤ 2 * (dense V t B).card := by
  have he : (dense V t B).card + (sparse V t B).card = (independent B).card :=
    card_filter_add_card_filter_not _
  have hs : (sparse V t B).card * (2 * finrank ℝ E) ≤
      (independent B).card * finrank ℝ E := by
    calc
      _ = ∑ _ ∈ sparse V t B, 2 * finrank ℝ E := by simp
      _ ≤ ∑ A ∈ sparse V t B, (B \ closure V A).card := by
        refine sum_le_sum fun A ha => ?_
        have hle := (mem_sparse.mp ha).2
        exact le_trans (by omega : 2 * finrank ℝ E ≤ B.card - (closure V A).card)
          (le_card_sdiff _ _)
      _ ≤ ∑ A ∈ independent B, A.card := count_extensions hb t
      _ ≤ ∑ _ ∈ independent B, finrank ℝ E :=
        sum_le_sum fun _ ha => independent_card (mem_independent.mp ha).2
      _ = _ := by simp
  rw [← Nat.mul_assoc] at hs
  have := Nat.le_of_mul_le_mul_right hs hn
  omega

/-- Rich hyperplanes drawn from the arrangement. -/
def rich (V : Finset E) (t : ℕ) : Finset (Finset E) :=
  V.powerset.filter fun B => t + 2 * finrank ℝ E ≤ B.card ∧ ∃ h : Form E, Ray V B h

omit [FiniteDimensional ℝ E] in
@[simp] theorem mem_rich :
    B ∈ rich V t ↔ t + 2 * finrank ℝ E ≤ B.card ∧ ∃ h : Form E, Ray V B h := by
  unfold rich
  rw [mem_filter]
  exact ⟨And.right, fun hh => ⟨mem_powerset.mpr hh.2.choose_spec.subset, hh⟩⟩

/-- The incidence statistic used by the probabilistic part of the proof. -/
def densePairs (V : Finset E) (t : ℕ) : ℕ :=
  ∑ R ∈ V.powersetCard (finrank ℝ E - 1), (dense V t R).card

omit [FiniteDimensional ℝ E] in
theorem dense_count (V : Finset E) (t : ℕ) :
    ∑ B ∈ rich V t, (dense V t B).card ≤ densePairs V t := by
  unfold densePairs
  rw [← card_sigma, ← card_sigma]
  apply card_le_card_of_surjOn (fun p : (Σ _ : Finset E, Finset E) =>
    (⟨closure V p.1, p.2⟩ : Σ _ : Finset E, Finset E))
  rintro ⟨B, A⟩ hp
  obtain ⟨hb, ha⟩ := mem_sigma.mp hp
  obtain ⟨_, h, hh⟩ := mem_rich.mp hb
  obtain ⟨hai, hat⟩ := mem_dense.mp ha
  obtain ⟨R, hr, har, he⟩ := hh.extend hai
  refine ⟨⟨R, A⟩, mem_sigma.mpr ⟨hr, ?_⟩, ?_⟩
  · exact mem_dense.mpr ⟨mem_independent.mpr ⟨har, (mem_independent.mp hai).2⟩, hat⟩
  · exact congrArg (fun T => Sigma.mk (β := fun _ : Finset E => Finset E) T A) he

theorem incident_count (hn : 0 < finrank ℝ E) (V : Finset E) (t : ℕ) :
    ((rich V t).biUnion (incident V)).card ≤ 4 * densePairs V t := by
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ B ∈ rich V t, 4 * (dense V t B).card := by
      refine sum_le_sum fun B hb => ?_
      obtain ⟨ht, h, hh⟩ := mem_rich.mp hb
      have := hh.incidence
      have := chamber_count B
      have := half_dense hn hh.subset ht
      omega
    _ ≤ _ := by
      rw [← mul_sum]
      exact Nat.mul_le_mul_left _ (dense_count V t)

end
end Cube
