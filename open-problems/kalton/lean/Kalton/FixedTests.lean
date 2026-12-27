import Kalton.Minimum

/-!
# The two limits at a fixed finite set

For a finite set the distance to the associated subspace has a limit
given by the profile. For its complement only the weak limit is needed.
-/
noncomputable section
open Set Filter Topology
namespace Kalton.Bands
open Profile

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {J : Type*} {U : Ultrafilter J} {X : J → E}
variable (B : Bands E)

theorem finite_test (hr : ReflexiveSpace E) {P : Profile E} (hp : Approaches U X P)
    {A : Set B.I} (ha : A.Finite) :
    Tendsto (fun i ↦ B.valAt (pt (X i)) A) U (𝓝 (B.valAt P A)) := by
  choose z hz hv hm using fun i ↦ B.minimizer hr (pt (X i)) A
  obtain ⟨M,_,hM⟩ := hp.bounded
  have hb (i : J) : ‖z i‖ ≤ 2*M := by
    have hh := hm i
    rw [pt_zero] at hh
    exact hh.trans (by linarith [hM i])
  obtain ⟨u,hu,ht⟩ := B.finite_limit U ha hz hb
  have hl := Profile.varying (P := fun i ↦ pt (X i)) (Q := P) hp.value ht
  have he : P.F u = B.valAt P A := by
    refine le_antisymm (le_ciInf ?_) (B.val_le P hu)
    intro w
    apply le_of_tendsto_of_tendsto' hl (hp.value w.val)
    intro i
    exact (hv i).trans_le (B.val_le _ w.property)
  rw [← he]
  exact hl.congr' (Eventually.of_forall hv)

theorem complementary_test {P : Profile E} (hp : Approaches U X P)
    {A : Set B.I} (ha : A.Finite) :
    Tendsto (fun i ↦ B.valAt (pt (X i)) Aᶜ) U (𝓝 (B.valAt (pt P.x) Aᶜ)) := by
  obtain ⟨Z,hZ,h⟩ := B.correct hp.weak hp.bounded ha
  have hz (i : J) : X i - (P.x + Z i) ∈ B.space Aᶜ := by
    intro k hk
    have hk' : k ∈ A := not_not.mp hk
    rw [← sub_sub,map_sub,h i k hk',sub_self]
  have hev (i : J) : B.valAt (pt (X i)) Aᶜ = B.valAt (pt (P.x + Z i)) Aᶜ := by
    apply le_antisymm (B.val_const_coset _ _ (hz i))
    apply B.val_const_coset
    rw [← neg_sub]
    exact (B.space _).neg_mem (hz i)
  have ht := hZ.norm
  rw [norm_zero] at ht
  have hu := ht.const_add (B.valAt (pt P.x) Aᶜ)
  have hl := ht.const_sub (B.valAt (pt P.x) Aᶜ)
  rw [add_zero] at hu
  rw [sub_zero] at hl
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu
  · intro i
    have he := B.val_pt_lip P.x (P.x + Z i) Aᶜ
    rw [norm_sub_rev,add_sub_cancel_left] at he
    dsimp only
    rw [hev i]
    exact sub_le_iff_le_add.mpr he
  · intro i
    have he := B.val_pt_lip (P.x + Z i) P.x Aᶜ
    rw [add_sub_cancel_left] at he
    dsimp only
    rw [hev i]
    exact he

end Kalton.Bands
