import Kalton.Resolution
import Kalton.Generate

/-!
# A finite-dimensional block system at every density

Induct on the cardinality of a dense set. The increment belonging to a
vector in a well-order of minimum order type has strictly smaller density.
No regularity of the cardinal is used.
-/
noncomputable section
open Set Cardinal Topology TopologicalSpace
namespace Kalton

universe u

variable {E I : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Resolution

/-- Only the size of the selected initial segment matters for this bound. -/
theorem generated [LinearOrder I] (hr : ReflexiveSpace E) (v : I → E) (hv : DenseRange v) :
    ∃ R : Resolution E I, ∀ i, ∃ t : Set (imL (R.jump i)), Dense t ∧
      #t ≤ max ℵ₀ #(Iic i) := by
  obtain ⟨C⟩ := Terms.choices hr
  let w : I → E × StrongDual ℝ E := fun i ↦ (v i,0)
  let A (s : Set I) := C.pair (w '' s)
  let D (s : Set I) := Classical.choice ((A s).cut_exists hr)
  have he (s : Set I) : ((A s).U : Set E) = closure (insert 0 (C.left (w '' s))) := rfl
  have hn {s t : Set I} (h : s ⊆ t) := (D s).nested (D t)
    (C.mono (image_mono h)).1 (C.mono (image_mono h)).2
  have earlier (i : I) (x : E) : (D (Iio i)).P x ∈ closure
      (insert (0 : E) {z | ∃ j < i, (D (Iic j)).P z = z}) := by
    have hu := (D (Iio i)).mem x
    change (D (Iio i)).P x ∈ ((A (Iio i)).U : Set E) at hu
    rw [he] at hu
    refine closure_mono (insert_subset_insert ?_) hu
    rintro _ ⟨a,ha,rfl⟩
    obtain ⟨j,hj,h⟩ := Terms.earlier w i a ha
    refine ⟨j,hj,(D (Iic j)).fix ?_⟩
    exact subset_closure (show a.1 ∈ insert 0 (C.left (w '' Iic j)) from Or.inr ⟨a,h,rfl⟩)
  have full (x : E) : x ∈ closure (insert (0 : E) {z | ∃ j, (D (Iic j)).P z = z}) := by
    refine closure_mono ?_ (hv x)
    rintro _ ⟨i,rfl⟩
    refine Or.inr ⟨i, (D (Iic i)).fix ?_⟩
    exact subset_closure (show v i ∈ insert 0 (C.left (w '' Iic i)) from Or.inr
      ⟨w i, Terms.mem_hull (mem_image_of_mem w (mem_Iic.mpr le_rfl)), rfl⟩)
  let R : Resolution E I := ⟨fun s ↦ (D s).P, fun s x ↦ (D s).fix ((D s).mem x),
    fun s ↦ (D s).short, fun h ↦ hn h, earlier, full⟩
  refine ⟨R,fun i ↦ ?_⟩
  let s : Set E := insert 0 (C.left (w '' Iic i))
  refine ⟨(R.jump i).rangeRestrict '' s, ?_,
    mk_image_le.trans (C.left_card (le_max_left _ _) (mk_image_le.trans (le_max_right _ _)))⟩
  rintro ⟨z,hz⟩
  have hu : z ∈ closure s := by
    obtain ⟨x,hx⟩ := hz
    change R.jump i x = z at hx
    rw [← hx, R.jump_apply]
    have hsub : (A (Iio i)).U ≤ (A (Iic i)).U :=
      (C.mono (image_mono Iio_subset_Iic_self)).1
    exact (A (Iic i)).U.sub_mem ((D (Iic i)).mem x) (hsub ((D (Iio i)).mem x))
  refine image_closure_subset_closure_image (R.jump i).rangeRestrict.continuous ?_
  refine ⟨z,hu,Subtype.ext ?_⟩
  change R.jump i z = z
  obtain ⟨x,hx⟩ := hz
  change R.jump i x = z at hx
  rw [← hx, R.jump_proj]

end Resolution

/-- A property indexed by a cardinal, allowing the space itself to change
as the induction proceeds. -/
private def HasBandsAt (c : Cardinal.{u}) : Prop :=
  ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X], ReflexiveSpace X →
    ∀ s : Set X, Dense s → #s = c → Nonempty (Bands X)

private theorem size_prefix {c : Cardinal.{u}} (hc : ℵ₀ < c) (i : c.ord.ToType) :
    max ℵ₀ #(Iic i) < c := by
  have hi := mk_Iio_ord_toType i
  have he : Iic i = insert i (Iio i) := by
    ext x
    simp [le_iff_eq_or_lt]
  rw [he]
  refine max_lt hc (mk_insert_le.trans_lt ?_)
  exact (Terms.add_small (le_max_left ℵ₀ #(Iio i)) (le_max_right _ _)
    (one_le_aleph0.trans (le_max_left _ _))).trans_lt (max_lt hc hi)

private theorem by_density (c : Cardinal.{u}) : HasBandsAt c := by
  refine Cardinal.lt_wf.induction (C := HasBandsAt) c ?_
  intro κ ih X _ _ hr s hs hκ
  rcases le_or_gt κ ℵ₀ with h | h
  · haveI : Countable s := mk_le_aleph0_iff.mp (hκ.trans_le h)
    letI : SeparableSpace X := isSeparable_univ_iff.mp
      (show IsSeparable (univ : Set X) from ⟨s,to_countable _,fun x _ ↦ hs x⟩)
    exact separable_bands
  let J := κ.ord.ToType
  obtain ⟨e⟩ := Cardinal.eq.mp ((mk_ord_toType κ).trans hκ.symm)
  let v : J → X := fun j ↦ (e j).val
  have hv : DenseRange v := by
    intro x
    refine closure_mono ?_ (hs x)
    intro z hz
    exact ⟨e.symm ⟨z,hz⟩,congrArg Subtype.val (e.apply_symm_apply ⟨z,hz⟩)⟩
  obtain ⟨R,hR⟩ := Resolution.generated hr v hv
  have H (i : J) : Nonempty (Bands (imL (R.jump i))) := by
    obtain ⟨t,ht,htc⟩ := hR i
    exact ih #t (htc.trans_lt (size_prefix h i)) _
      (closed_subspace hr _ (R.split.closed i)) t ht rfl
  exact R.split.refine (fun i ↦ Classical.choice (H i))

theorem bands_exist (hr : ReflexiveSpace E) : Nonempty (Bands E) :=
  by_density #(univ : Set E) E hr univ dense_univ rfl

end Kalton
