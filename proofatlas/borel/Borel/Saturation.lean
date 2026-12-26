import Borel.Repair
import Mathlib.MeasureTheory.Measure.MeasureSpace

/-!
# Countable saturation

Close a measurable null defect under countably many nonsingular
automorphisms and their inverses. This is done before the number of copies
is known. The original bijection survives on the complement of the closure.
-/

open Set Function MeasureTheory

namespace BorelRepair
variable {X : Type*} [MeasurableSpace X] {G : Motions X} {A B N Y : Set X}

/-- A countable collection of moves, closed under inverses. No enumeration
of the generated group is needed. -/
theorem saturate {ι : Type*} [Countable ι] (u : ι → X → X) (μ : Measure X)
    (inv : ∀ i, ∃ j, LeftInverse (u j) (u i))
    (ms : ∀ i S, MeasurableSet S → MeasurableSet (u i '' S))
    (ns : ∀ i S, MeasurableSet S → μ S = 0 → μ (u i '' S) = 0)
    (mn : MeasurableSet N) (nn : μ N = 0) :
    ∃ Y, N ⊆ Y ∧ MeasurableSet Y ∧ μ Y = 0 ∧ ∀ i x, u i x ∈ Y ↔ x ∈ Y := by
  let S : ℕ → Set X := Nat.rec (motive := fun _ => Set X) N
    (fun _ s => ⋃ i, u i '' s)
  have ok : ∀ n, MeasurableSet (S n) ∧ μ (S n) = 0 := by
    intro n
    induction n with
    | zero => exact ⟨mn, nn⟩
    | succ n ih =>
      exact ⟨MeasurableSet.iUnion fun i => ms i _ ih.1,
        measure_iUnion_null fun i => ns i _ ih.1 ih.2⟩
  let Y := ⋃ n, S n
  have step (i : ι) : MapsTo (u i) Y Y := by
    intro x hx
    obtain ⟨n, hn⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨n+1, mem_iUnion.mpr ⟨i, x, hn, rfl⟩⟩
  refine ⟨Y, subset_iUnion S 0, MeasurableSet.iUnion fun n => (ok n).1,
    measure_iUnion_null fun n => (ok n).2, fun i x => ⟨?_, fun hx => step i hx⟩⟩
  obtain ⟨j, h⟩ := inv i
  exact fun hx => (h x) ▸ (step j hx : u j (u i x) ∈ Y)

/-- Restricting the two partitions at once needs invariance under the
original motions. -/
theorem Equidecomp.outside (h : Equidecomp G A B) (hy : MeasurableSet Y)
    (stable : ∀ f, G.allow f → ∀ x, f x ∈ Y ↔ x ∈ Y) :
    Equidecomp G (A \ Y) (B \ Y) := by
  have cut {I : Type} {s : I → Set X} {U : Set X} (hs : Tiles U s) :
      Tiles (U \ Y) (fun i => s i \ Y) := by
    refine ⟨fun i => (hs.borel i).diff hy, fun i _ hx => ⟨hs.sub i hx.1, hx.2⟩, ?_,
      fun _ _ _ hx hy' => hs.unique hx.1 hy'.1⟩
    intro x hx
    obtain ⟨i, hi⟩ := hs.covers x hx.1
    exact ⟨i, hi, hx.2⟩
  obtain ⟨I, hI, s, u, hu, ha, hb⟩ := h
  refine ⟨I, hI, _, u, hu, cut ha, ?_⟩
  have eq : (fun i => u i '' (s i \ Y)) = (fun i => (u i '' s i) \ Y) := by
    funext i
    ext x
    constructor
    · rintro ⟨a, ⟨ha', hn⟩, rfl⟩
      exact ⟨⟨a, ha', rfl⟩, fun hh => hn ((stable _ (hu i) a).mp hh)⟩
    · rintro ⟨⟨a, ha', rfl⟩, hn⟩
      exact ⟨a, ⟨ha', fun hh => hn ((stable _ (hu i) a).mpr hh)⟩, rfl⟩
  rw [eq]
  exact cut hb

def OffNull (G : Motions X) (μ : Measure X) (A B : Set X) : Prop :=
  ∃ U V : Set X, MeasurableSet U ∧ MeasurableSet V ∧ μ U = 0 ∧ μ V = 0 ∧
    Equidecomp G (A \ U) (B \ V)

/-- Saturate an almost-everywhere matching under a countable motion system
and a sequence of changes of scale, in both directions. -/
theorem OffNull.close {μ : Measure X} (h : OffNull G μ A B)
    (count : Set.Countable {f | G.allow f})
    (ns : ∀ f, G.allow f → ∀ S, MeasurableSet S → μ S = 0 → μ (f '' S) = 0)
    (e : ℕ → X ≃ᵐ X)
    (nse : ∀ i S, MeasurableSet S → μ S = 0 →
      μ (e i '' S) = 0 ∧ μ ((e i).symm '' S) = 0) :
    ∃ Y, MeasurableSet Y ∧ μ Y = 0 ∧
      (∀ f, G.allow f → ∀ x, f x ∈ Y ↔ x ∈ Y) ∧
      (∀ i x, e i x ∈ Y ↔ x ∈ Y) ∧ Equidecomp G (A \ Y) (B \ Y) := by
  obtain ⟨U, V, mu, mv, nu, nv, hoff⟩ := h
  let W := {f | G.allow f}
  letI : Countable ↥W := count
  let T := ↥W ⊕ (ℕ ⊕ ℕ)
  let u : T → X → X := Sum.elim Subtype.val
    (Sum.elim (fun i => e i) (fun i => (e i).symm))
  have inv : ∀ i, ∃ j, LeftInverse (u j) (u i) := by
    rintro (f | i | i)
    · obtain ⟨g, hg, hl, _⟩ := G.inv f.property
      exact ⟨.inl ⟨g, hg⟩, hl⟩
    · exact ⟨.inr (.inr i), (e i).symm_apply_apply⟩
    · exact ⟨.inr (.inl i), (e i).apply_symm_apply⟩
  have hm : ∀ i S, MeasurableSet S → MeasurableSet (u i '' S) := by
    rintro (f | i | i) S hs
    · exact Motions.image (G := G) f.property hs
    · exact (e i).measurableSet_image.mpr hs
    · exact (e i).symm.measurableSet_image.mpr hs
  have hn : ∀ i S, MeasurableSet S → μ S = 0 → μ (u i '' S) = 0 := by
    rintro (f | i | i) S hs hz
    · exact ns _ f.property S hs hz
    · exact (nse i S hs hz).1
    · exact (nse i S hs hz).2
  obtain ⟨Y, hy, my, ny, invY⟩ :=
    saturate u μ inv hm hn (mu.union mv) (measure_union_null nu nv)
  have st : ∀ f, G.allow f → ∀ x, f x ∈ Y ↔ x ∈ Y :=
    fun f hf => invY (.inl ⟨f, hf⟩)
  refine ⟨Y, my, ny, st, fun i => invY (.inr (.inl i)), ?_⟩
  have eq {S W' : Set X} (hw : W' ⊆ Y) : (S \ W') \ Y = S \ Y := by
    ext x
    exact ⟨fun hx => ⟨hx.1.1, hx.2⟩, fun hx => ⟨⟨hx.1, fun h' => hx.2 (hw h')⟩, hx.2⟩⟩
  have h' := hoff.outside my st
  rwa [eq (subset_union_left.trans hy), eq (subset_union_right.trans hy)] at h'

end BorelRepair
#print axioms BorelRepair.OffNull.close
