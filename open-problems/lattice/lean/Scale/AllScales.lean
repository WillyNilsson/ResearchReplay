import Scale.Density

/-! The general fixed-scale estimate, in an integral form.
For k below 2^(2^m) the binary logarithm of the color count is at most
(2 L)(4 · 2^(L−1))(mL + 1). -/
noncomputable section
namespace Scale
open Finset Classical
variable {L h k m : ℕ}

abbrev Spec (L h : ℕ) := Fin h × (Fin (L-1) → Fin h)

def others (p : Spec L h) : Finset (Fin h) := (univ.image p.2).erase p.1

def toTest (r : Row L h) : Test :=
  fun i ↦ if hi : i < h then mode (r ⟨i,hi⟩) else Mode.skip

def useful (hL : 0 < L) (p : Spec L h) := allowed hL p.1 (others p)

theorem useful_mem (hL : 0 < L) {p : Spec L h} {r : Row L h}
    (hr : r ∈ useful hL p) (i : Fin h) (hi : i=p.1 ∨ i ∈ others p) :
    toTest r i.val = modeAt p.1.val i.val := by
  have hh := Fintype.mem_piFinset.mp hr i
  simp only [toTest,dif_pos i.isLt]
  by_cases e : i=p.1
  · subst i
    simp [matchSet] at hh
    simp [hh,mode]
  have hi' := hi.resolve_left e
  simp only [matchSet,if_neg e, if_pos hi',mem_product, mem_singleton, mem_erase] at hh
  have hn : (r i).2.val ≠ 0 := fun h ↦ hh.2.1 (Fin.ext h)
  have he : i.val ≠ p.1.val := fun h ↦ e (Fin.ext h)
  simp [mode,hn,hh.1,modeAt,he]

theorem prescribe (hL : 0 < L) {s : Finset ℕ} {d : ℕ} (hd : d ∈ s)
    (hs : ∀ i ∈ s, i < h) (hc : s.card ≤ L) :
    ∃ p : Spec L h, ∀ r ∈ useful hL p, Fits s d (toTest r) := by
  let u := s.erase d
  let pivot : Fin h := ⟨d,hs _ hd⟩
  let f (i : ↥u) : Fin h := ⟨i.val, hs _ (mem_erase.mp i.property).2⟩
  have hu : Fintype.card ↥u ≤ Fintype.card (Fin (L-1)) := by
    simp [u,card_erase_of_mem hd]
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hu
  let p : Spec L h := (pivot,Function.extend e f (fun _ ↦ pivot))
  refine ⟨p,?_⟩
  intro r hr i hi
  by_cases he : i=d
  · subst i
    exact useful_mem hL hr pivot (.inl rfl)
  let a : ↥u := ⟨i,mem_erase.mpr ⟨he,hi⟩⟩
  refine useful_mem hL hr (f a) (.inr (mem_erase.mpr ⟨?_,?_⟩))
  · exact fun g ↦ he (congrArg Fin.val g)
  exact mem_image.mpr ⟨e a,mem_univ _,e.injective.extend_apply f (fun _ ↦ pivot) a⟩

theorem general_suite (hL : 0 < L) (hh : h ≤ 2^m) :
    ∃ t, Suite L h t ∧ t.card ≤ density L * (m*L+1) := by
  letI : Nonempty (Row L h) := ⟨fun _ ↦ (false,⟨0,hL⟩)⟩
  have hr : 0 < density L := by
    unfold density; exact Nat.mul_pos (Nat.mul_pos (by decide) hL)
      (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))
  have hp : Fintype.card (Spec L h) < 2^(m*L+1) := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_pi_const,Fintype.card_fin,
      ← pow_succ',Nat.sub_add_cancel hL]
    exact (Nat.pow_le_pow_left hh L).trans_lt
      (by rw [← pow_mul]; exact Nat.pow_lt_pow_right (by decide) (by omega))
  have ha (p : Spec L h) :
      Fintype.card (Row L h) ≤ density L * (useful hL p).card := by
    apply allowed_mass hL (notMem_erase _ _)
    exact card_erase_le.trans (card_image_le.trans (by simp))
  obtain ⟨g,hg⟩ := hit_all (useful hL) hr hp ha
  refine ⟨univ.image (fun i ↦ toTest (g i)),?_,card_image_le.trans (by simp)⟩
  intro s d hd hs hc
  obtain ⟨p,hp⟩ := prescribe hL hd hs hc
  obtain ⟨i,hi⟩ := hg p
  exact ⟨_,mem_image_of_mem _ (mem_univ i),hp _ hi⟩

theorem all_scales (hL : 0 < L) (hk : k < 2^(2^m)) :
    Periodic k L (2^(density L * (m*L + 1))) (diameter k L) (period k L) := by
  obtain ⟨t,ht,ct⟩ := general_suite hL (le_refl (2^m))
  exact color_by_tests hL hk ht (Nat.pow_le_pow_right (by decide) ct)

end Scale
