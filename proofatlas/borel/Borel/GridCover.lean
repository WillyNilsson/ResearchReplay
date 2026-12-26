import Borel.Folding
import Borel.Packing

/-!
# Rescaling a tiling and folding bounded sets

A bounded source meets only finitely many cells. Intersect the exceptional
part of the source with each of them and move these intersections back to
labelled copies of the exceptional part of the base cell. Conjugation by a
measurable change of scale supplies the same construction at finer scales.
-/

open Set Function
open scoped Classical
noncomputable section

namespace BorelRepair.Grid

variable {X K : Type*} [MeasurableSpace X] {G : Motions X}
  {Y Q A : Set X} {Bdd : Set X → Prop}

/-- Move each portion of a bounded set into a separate copy of the base cell. -/
theorem folds (T : Grid G Y Q Bdd K) (hA : MeasurableSet A) (bA : Bdd A) :
    ∃ m : ℕ, Folds G (A ∩ Y) (Y ∩ Q) m := by
  obtain ⟨s, hs⟩ := T.finite A bA
  let e := (Fintype.equivFin ↥s).symm
  let t (j : Fin (Fintype.card ↥s)) := T.shift (e j)
  let cell (j : Fin (Fintype.card ↥s)) := (A ∩ Y) ∩ t j '' Q
  choose v hv hl hr using fun j => G.inv (T.allow (e j))
  refine ⟨Fintype.card ↥s, cell, v, ?_, hv, ?_⟩
  · refine ⟨fun j => (hA.inter T.hY).inter (Motions.image (T.allow (e j)) T.hQ),
      fun _ _ h => h.1, ?_, ?_⟩
    · intro x hx
      obtain ⟨i, hi⟩ := T.covers x
      let k : ↥s := ⟨i, hs i _ hx.1 hi⟩
      refine ⟨e.symm k, hx, ?_⟩
      change x ∈ T.shift (e (e.symm k)) '' Q
      rw [e.apply_symm_apply]
      exact hi
    · intro i j x hi hj
      exact e.injective (Subtype.ext (T.unique hi.2 hj.2))
  · intro j x hx
    refine ⟨(T.stable (hv j) x).mpr hx.1.2, ?_⟩
    obtain ⟨y, hy, rfl⟩ := hx.2
    exact show v j (t j y) ∈ Q from (hl j y).symm ▸ hy

/-- Transport the entire tiling. The final movement family still consists
of allowed maps as only conjugates enter the transported grid. -/
def rescale (T : Grid G Y Q Bdd K) (e : X ≃ᵐ X)
    (hn : ∀ f, G.allow f → G.allow (e ∘ f ∘ e.symm))
    (_he : ∀ x, e x ∈ Y ↔ x ∈ Y)
    (hb : ∀ S, Bdd S → Bdd (e.symm '' S)) : Grid G Y (e '' Q) Bdd K := by
  let t (i : K) := e ∘ T.shift i ∘ e.symm
  have heq (i : K) (x : X) : x ∈ t i '' (e '' Q) ↔ e.symm x ∈ T.shift i '' Q := by
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨y, hy, by simp [t]⟩
    · rintro ⟨y, hy, hh⟩
      exact ⟨e y, ⟨y, hy, rfl⟩, by simp [t, hh]⟩
  refine ⟨t, T.base, ?_, fun i => hn _ (T.allow i), T.hY,
    e.measurableSet_image.mpr T.hQ, T.stable, ?_, ?_, ?_, T.bounded_image⟩
  · funext x
    simp [t, T.zero]
  · intro x
    obtain ⟨i, hi⟩ := T.covers (e.symm x)
    exact ⟨i, (heq i x).mpr hi⟩
  · intro i j x hi hj
    exact T.unique ((heq _ _).mp hi) ((heq _ _).mp hj)
  · intro E hE
    obtain ⟨s, hs⟩ := T.finite _ (hb _ hE)
    exact ⟨s, fun i x hx hi => hs i (e.symm x) ⟨x, hx, rfl⟩ ((heq _ _).mp hi)⟩

end BorelRepair.Grid

#print axioms BorelRepair.Grid.folds
#print axioms BorelRepair.Grid.rescale
