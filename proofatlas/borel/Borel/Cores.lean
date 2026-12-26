import Borel.Saturation
import Borel.Tower

/-!
# Measurable cores of a Lebesgue equidecomposition

The starting input allows pieces measurable in the completion of μ. For
each such piece take a measurable subset with null complement in the piece.
Disjointness survives, and the two omitted sets are measurable and null.
-/

open Set MeasureTheory

namespace BorelRepair

variable {X : Type*} [MeasurableSpace X] {G : Motions X} {A B : Set X}

/-- The initial measurable equidecomposition. In the Borel space of a real
Euclidean space, `NullMeasurableSet` for volume allows Lebesgue pieces. -/
def LebesgueEquidecomp (G : Motions X) (μ : Measure X) (A B : Set X) : Prop :=
  ∃ (I : Type) (_ : Finite I) (s : I → Set X) (u : I → X → X),
    (∀ i, G.allow (u i)) ∧ (∀ i, NullMeasurableSet (s i) μ) ∧
    (⋃ i, s i) = A ∧ Pairwise (fun i j => Disjoint (s i) (s j)) ∧
    (⋃ i, u i '' s i) = B ∧ Pairwise (fun i j => Disjoint (u i '' s i) (u j '' s j))

/-- The selected cores tile the complement of the residual set and the
residual set itself is measurable and null. -/
private theorem core_tiles {I : Type} [Finite I] {μ : Measure X} {s t : I → Set X}
    (mA : MeasurableSet A) (hs : (⋃ i, s i) = A)
    (hd : Pairwise (fun i j => Disjoint (s i) (s j)))
    (mt : ∀ i, MeasurableSet (t i)) (ht : ∀ i, t i ⊆ s i)
    (hn : ∀ i, μ (s i \ t i) = 0) :
    ∃ U : Set X, MeasurableSet U ∧ μ U = 0 ∧ Tiles (A \ U) t := by
  let U := A \ ⋃ i, t i
  have sub : U ⊆ ⋃ i, s i \ t i := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (show x ∈ ⋃ i, s i from hs.symm ▸ hx.1)
    exact mem_iUnion.mpr ⟨i, hi, fun ht' => hx.2 (mem_iUnion.mpr ⟨i, ht'⟩)⟩
  refine ⟨U, mA.diff (MeasurableSet.iUnion mt),
    measure_mono_null sub (measure_iUnion_null hn), mt, ?_, ?_, ?_⟩
  · intro i x hx
    refine ⟨?_, fun hu => hu.2 (mem_iUnion.mpr ⟨i, hx⟩)⟩
    rw [← hs]
    exact mem_iUnion.mpr ⟨i, ht i hx⟩
  · intro x hx
    apply mem_iUnion.mp
    exact Classical.byContradiction fun ht' => hx.2 ⟨hx.1, ht'⟩
  · intro i j x hi hj
    exact Classical.byContradiction fun h =>
      disjoint_left.mp (hd h) (ht i hi) (ht j hj)

/-- The only measure condition on the motions needed for this step is
that their images of null sets are null, even for subsets of null sets. -/
theorem LebesgueEquidecomp.cores {μ : Measure X} (h : LebesgueEquidecomp G μ A B)
    (ma : MeasurableSet A) (mb : MeasurableSet B)
    (ns : ∀ f, G.allow f → ∀ S, μ S = 0 → μ (f '' S) = 0) :
    OffNull G μ A B := by
  obtain ⟨I, hI, s, u, hu, ms, ca, da, cb, db⟩ := h
  choose t ht mt et using fun i => (ms i).exists_measurable_subset_ae_eq
  have hn (i) : μ (s i \ t i) = 0 := (ae_eq_set.mp (et i)).2
  obtain ⟨U, mU, nU, tu⟩ := core_tiles ma ca da mt ht hn
  have hm (i) : μ ((u i '' s i) \ (u i '' t i)) = 0 := by
    apply measure_mono_null _ (ns (u i) (hu i) _ (hn i))
    rintro _ ⟨⟨x, hx, rfl⟩, hy⟩
    exact ⟨x, ⟨hx, fun ht' => hy ⟨x, ht', rfl⟩⟩, rfl⟩
  obtain ⟨V, mV, nV, tv⟩ := core_tiles mb cb db
    (fun i => Motions.image (hu i) (mt i)) (fun i => image_mono (ht i)) hm
  exact ⟨U, V, mU, mV, nU, nV, I, hI, t, u, hu, tu, tv⟩

variable [NormedAddCommGroup X] [NormedSpace ℝ X] [BorelSpace X]

theorem proper_bounded {f : X → X} {S : Set X} (hf : (properMotions X).allow f)
    (hS : Bornology.IsBounded S) : Bornology.IsBounded (f '' S) :=
  (proper_isometry hf).lipschitz.isBounded_image hS

variable [FiniteDimensional ℝ X]

/-- Determinant one and translation invariance give exact volume preservation,
including for sets outside the completion. -/
theorem proper_measure (μ : Measure X) [μ.IsAddHaarMeasure] {f : X → X}
    (hf : (properMotions X).allow f) (S : Set X) : μ (f '' S) = μ S := by
  obtain ⟨U, v, hu, hf⟩ := hf
  have he : f = (fun x => x + v) ∘ (U.toLinearEquiv : X →ₗ[ℝ] X) := funext hf
  rw [he, image_comp, Set.image_add_right, measure_preimage_add_right,
    Measure.addHaar_image_linearMap, ← LinearEquiv.coe_det, hu]
  simp

theorem LebesgueEquidecomp.offNull {μ : Measure X} [μ.IsAddHaarMeasure]
    (h : LebesgueEquidecomp (properMotions X) μ A B)
    (ma : MeasurableSet A) (mb : MeasurableSet B) :
    OffNull (properMotions X) μ A B :=
  h.cores ma mb (fun _ hf S hn => (proper_measure μ hf S).trans hn)

end BorelRepair
