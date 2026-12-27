import Kalton.Density

/-!
# Coordinatewise limits of sets

We spell out the convergence in a power of the two point space. Every
ultrafilter has a limit, and all finite subsets of the limit are eventually
present. There is no countability restriction on the coordinates.
-/
noncomputable section
open Set Filter Topology
namespace Kalton
variable {I J : Type*} {U : Ultrafilter J} {a b : J → Set I} {A B : Set I}

def Settles (U : Ultrafilter J) (a : J → Set I) (A : Set I) : Prop :=
  ∀ k, ∀ᶠ i in U, k ∈ a i ↔ k ∈ A

namespace Settles

theorem limit (U : Ultrafilter J) (a : J → Set I) : ∃ A, Settles U a A := by
  refine ⟨{k | ∀ᶠ i in U, k ∈ a i},fun k ↦ ?_⟩
  by_cases h : ∀ᶠ i in U, k ∈ a i
  · exact h.mono (fun _ hi ↦ iff_of_true hi h)
  · exact (Ultrafilter.eventually_not.mpr h).mono (fun _ hi ↦ iff_of_false hi h)

theorem const (U : Ultrafilter J) (A : Set I) : Settles U (fun _ ↦ A) A :=
  fun _ ↦ Eventually.of_forall (fun _ ↦ Iff.rfl)

theorem subset (ha : Settles U a A) (hb : Settles U b B) (h : ∀ᶠ i in U, a i ⊆ b i) :
    A ⊆ B := by
  intro j hj
  obtain ⟨i,hi,hj',hk⟩ := (h.and ((ha j).and (hb j))).exists
  exact hk.mp (hi (hj'.mpr hj))

theorem below (ha : Settles U a A) {s : Set I} (hs : s.Finite) (h : s ⊆ A) :
    ∀ᶠ i in U, s ⊆ a i :=
  hs.eventually_all.mpr fun k hk ↦ (ha k).mono (fun _ he ↦ he.mpr (h hk))

theorem compl (ha : Settles U a A) : Settles U (fun i ↦ (a i)ᶜ) Aᶜ :=
  fun k ↦ (ha k).mono (fun _ hi ↦ not_congr hi)

theorem diff (ha : Settles U a A) (hb : Settles U b B) :
    Settles U (fun i ↦ a i \ b i) (A \ B) := by
  intro k
  filter_upwards [ha k,hb k] with i hi hj
  exact and_congr hi (not_congr hj)

theorem inter (ha : Settles U a A) (hb : Settles U b B) :
    Settles U (fun i ↦ a i ∩ b i) (A ∩ B) := by
  intro k
  filter_upwards [ha k,hb k] with i hi hj
  exact and_congr hi hj

theorem finite_approx (A : Set I) :
    ∃ (V : Ultrafilter (Finset I)) (s : Finset I → Set I), Settles V s A ∧
      ∀ i, (s i).Finite ∧ s i ⊆ A := by
  classical
  let V := Ultrafilter.of (atTop : Filter (Finset I))
  refine ⟨V,fun i ↦ ↑i ∩ A, ?_, fun i ↦ ⟨i.finite_toSet.inter_of_left _,inter_subset_right⟩⟩
  intro k
  have hh : ∀ᶠ i in V, ({k} : Finset I) ≤ i :=
    (eventually_ge_atTop _).filter_mono (Ultrafilter.of_le _)
  filter_upwards [hh] with i hi
  exact and_iff_right (Finset.singleton_subset_iff.mp hi)

end Settles

theorem large_witness {X : Type*} [Nonempty X] {p : J → X → Prop}
    (h : ∀ᶠ i in U, ∃ x, p i x) : ∃ f : J → X, ∀ᶠ i in U, p i (f i) := by
  classical
  choose f hf using fun i ↦ Classical.axiomOfChoice
    (show ∀ _ : Unit, ∃ x, (∃ z, p i z) → p i x from by
      intro
      by_cases hh : ∃ z, p i z
      · exact ⟨hh.choose,fun _ ↦ hh.choose_spec⟩
      · exact ⟨Classical.arbitrary X,fun hh' ↦ (hh hh').elim⟩)
  exact ⟨fun i ↦ f i (),h.mono (fun i hi ↦ hf i () hi)⟩

end Kalton
