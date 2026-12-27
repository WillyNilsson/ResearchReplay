import Oscillation.Basic

/-!
Select one frequency targeting a designated scale for each off-diagonal pair.
The first and last zeros may differ, so no regularity beyond continuity is needed.
-/
namespace Oscillation
noncomputable section

structure Design (φ : ℝ → ℝ) (m : ℕ) where
  t : Fin m → ℝ
  pos : ∀ i, 0 < t i
  ξ : Fin m → Fin m → ℝ
  b : Fin m → ℝ
  bound : ∀ i, |b i| ≤ 1
  a : ℝ
  good : 0 < a ∧ a ≤ 1
  response : ∀ i j, b j * ∏ l, φ (t i * ξ j l) = if j = i then a else 0

lemma locate_zeros {φ : ℝ → ℝ} (hc : Continuous φ) (h0 : φ 0 = 1)
    {s : ℝ} (hs : 0 < s) (hneg : φ s < 0) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ b < s ∧ φ a = 0 ∧ φ b = 0 ∧
      (∀ r, 0 ≤ r → r < a → φ r ≠ 0) ∧ (∀ r, b < r → r ≤ s → φ r ≠ 0) := by
  let Z := Set.Icc 0 s ∩ {r | φ r = 0}
  have hz : IsCompact Z := isCompact_Icc.inter_right (isClosed_eq hc continuous_const)
  have hn : Z.Nonempty := by
    obtain ⟨r, hr, hz'⟩ := intermediate_value_Icc' hs.le hc.continuousOn
      (show 0 ∈ Set.Icc (φ s) (φ 0) from ⟨hneg.le, by linarith⟩)
    exact ⟨r, hr, hz'⟩
  obtain ⟨a, ⟨⟨ha, ha'⟩, hφa⟩, hamin⟩ := hz.exists_isLeast hn
  obtain ⟨b, ⟨⟨hb, hb'⟩, hφb⟩, hbmax⟩ := hz.exists_isGreatest hn
  change φ a = 0 at hφa
  change φ b = 0 at hφb
  have ha0 : 0 < a := ha.lt_of_ne (by rintro rfl; linarith)
  have hb0 : 0 < b := hb.lt_of_ne (by rintro rfl; linarith)
  have hbs : b < s := hb'.lt_of_ne (by rintro rfl; linarith)
  refine ⟨a, b, ha0, hb0, hbs, hφa, hφb, ?_, ?_⟩
  · intro r hr hr' h
    exact hr'.not_ge (hamin ⟨⟨hr, hr'.le.trans ha'⟩, h⟩)
  · intro r hr hr' h
    exact hr.not_ge (hbmax ⟨⟨hb.trans hr.le, hr'⟩, h⟩)

lemma choose_pair {φ : ℝ → ℝ} (hc : Continuous φ) (h0 : φ 0 = 1)
    {s : ℝ} (hs : 0 < s) (hneg : φ s < 0) :
    ∃ T : ℝ, 1 < T ∧ ∀ x ∈ Set.Ioo 1 T, ∀ y ∈ Set.Ioo 1 T, x ≠ y →
        ∃ z, φ (y*z) = 0 ∧ φ (x*z) ≠ 0 := by
  obtain ⟨a,b,ha,hb,hbs,hφa,hφb,hlo,hhi⟩ := locate_zeros hc h0 hs hneg
  refine ⟨s / b, (one_lt_div hb).mpr hbs, ?_⟩
  rintro x ⟨hx,hx'⟩ y ⟨hy,_⟩ hxy
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  rcases hxy.lt_or_gt with h|h
  · refine ⟨a/y, by rw [mul_div_cancel₀ _ hy0.ne', hφa], hlo _ (by positivity) ?_⟩
    rw [← mul_div_assoc, div_lt_iff₀ hy0]
    nlinarith
  · refine ⟨b/y, by rw [mul_div_cancel₀ _ hy0.ne', hφb], hhi _ ?_ ?_⟩
    · rw [← mul_div_assoc, lt_div_iff₀ hy0]
      nlinarith
    · rw [← mul_div_assoc, div_le_iff₀ hy0]
      nlinarith [(lt_div_iff₀ hb).mp hx']

lemma design_exists {φ : ℝ → ℝ} (hc : Continuous φ) (h0 : φ 0 = 1)
    (hbound : ∀ x, |φ x| ≤ 1) {s : ℝ} (hs : 0 < s) (hneg : φ s < 0)
    {m : ℕ} (hm : 0 < m) : Nonempty (Design φ m) := by
  obtain ⟨T,hT,hpair⟩ := choose_pair hc h0 hs hneg
  let e := (Set.Ioo_infinite hT).natEmbedding _
  let t (i : Fin m) : ℝ := (e i.val).val
  have ht (i : Fin m) : t i ∈ Set.Ioo 1 T := (e i.val).property
  have hξ (j l : Fin m) : ∃ z, (j ≠ l → φ (t l * z) = 0) ∧ φ (t j * z) ≠ 0 := by
    by_cases h : j = l
    · exact ⟨0, by simp [h,h0]⟩
    obtain ⟨z,hz,hz'⟩ := hpair _ (ht j) _ (ht l)
      (fun he ↦ h (Fin.ext (e.injective (Subtype.ext he))))
    exact ⟨z, fun _ ↦ hz, hz'⟩
  choose ξ hξ0 hξ1 using hξ
  let A (j : Fin m) : ℝ := ∏ l, φ (t j * ξ j l)
  have hA (j : Fin m) : A j ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun l _ ↦ hξ1 j l)
  have hAb (j : Fin m) : |A j| ≤ 1 := by
    unfold A
    rw [Finset.abs_prod]
    exact Finset.prod_le_one (fun _ _ ↦ abs_nonneg _) (fun _ _ ↦ hbound _)
  letI : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  obtain ⟨j₀,_,hmin⟩ := Finset.exists_min_image Finset.univ (fun j ↦ |A j|) Finset.univ_nonempty
  refine ⟨⟨t, fun i ↦ zero_lt_one.trans (ht i).1, ξ, fun j ↦ |A j₀| / A j, ?_,
    |A j₀|, ⟨abs_pos.mpr (hA _), hAb _⟩, ?_⟩⟩
  · intro j
    rw [abs_div, abs_abs, div_le_one (abs_pos.mpr (hA j))]
    exact hmin _ (Finset.mem_univ _)
  · intro i j
    split_ifs with h
    · subst j
      exact div_mul_cancel₀ _ (hA i)
    · rw [Finset.prod_eq_zero (Finset.mem_univ i) (hξ0 j i h), mul_zero]

end
end Oscillation

