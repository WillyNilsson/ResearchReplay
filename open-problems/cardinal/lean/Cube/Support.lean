import Cube.Dual
import Mathlib.Algebra.BigOperators.Field

/-! A dual proof of the supporting-site property. -/

namespace Cube

open Finset

noncomputable section

variable {ι M : Type*} [Fintype ι] [Fintype M] [MetricSpace M]

def Sign (s : ι → ℝ) : Prop := ∀ i, s i = 1 ∨ s i = -1

variable {s : ι → ℝ} {a : M → ι → ℝ} {F : ι → M → ℝ} {f : M → ℝ}

omit [Fintype ι] in
theorem Sign.neg (hs : Sign s) : Sign (-s) := by
  intro i
  rcases hs i with h | h <;> simp [h]

theorem Sign.le_one (hs : Sign s) : ‖s‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
  rcases hs i with h | h <;> simp [h]

/-- At a site with positive charge, a maximizing potential has an
incoming tight edge from some other active site. We prove it by raising the
potential at this site and extending it by the maximum of two Lipschitz functions. -/
theorem Isometric.incoming {z : M} (ha : Isometric a) (hs : Sign s)
    (hf : UnitLip f) (hopt : value a s f = 1) (hz : 0 < a z ⬝ᵥ s) :
    ∃ w, a w ≠ 0 ∧ w ≠ z ∧ f z - f w = dist z w := by
  classical
  by_contra! hno
  have he : ∃ ε : ℝ, 0 < ε ∧ ∀ w, a w ≠ 0 → w ≠ z → f z + ε - dist z w ≤ f w := by
    let B := univ.filter (fun w => a w ≠ 0 ∧ w ≠ z)
    by_cases h : B.Nonempty
    · obtain ⟨x, hx, hmin⟩ := B.exists_min_image (fun w => f w - f z + dist z w) h
      obtain ⟨ha', hx'⟩ := (mem_filter.mp hx).2
      have ht := lt_of_le_of_ne (hf z x) (hno x ha' hx')
      refine ⟨f x - f z + dist z x, by linarith, fun w hw hne => ?_⟩
      specialize hmin w (mem_filter.mpr ⟨mem_univ _, hw, hne⟩)
      linarith
    · exact ⟨1, zero_lt_one, fun w hw hne =>
        (h ⟨w, mem_filter.mpr ⟨mem_univ _, hw, hne⟩⟩).elim⟩
  obtain ⟨ε, hε, hsl⟩ := he
  let g := fun w => max (f w) (f z + ε - dist z w)
  have hg : UnitLip g := by
    intro x y
    refine sub_le_iff_le_add.mpr (max_le ?_ ?_)
    · have h : f y ≤ g y := le_max_left _ _
      linarith [hf x y]
    · have h : f z + ε - dist z y ≤ g y := le_max_right _ _
      linarith [dist_triangle z x y]
  have hval : value a s f < value a s g := by
    unfold value
    refine sum_lt_sum (fun w _ => ?_) ⟨z, mem_univ _, mul_lt_mul_of_pos_left ?_ hz⟩
    · by_cases hwz : w = z
      · subst w
        exact mul_le_mul_of_nonneg_left (le_max_left _ _) hz.le
      by_cases hw : a w = 0
      · simp [hw]
      · simp [g, max_eq_left (hsl w hw hwz)]
    · simpa [g] using (show f z < f z + ε from lt_add_of_pos_right _ hε)
  exact (ha.le hg s).trans hs.le_one |>.not_gt (hopt ▸ hval)

def average (F : ι → M → ℝ) (s : ι → ℝ) (z : M) : ℝ :=
  (∑ i, s i * F i z) / Fintype.card ι

omit [Fintype ι] [Fintype M] in
theorem sign_lip (hF : ∀ i, UnitLip (F i)) (hs : Sign s) (x y : M) (i : ι) :
    s i * F i x - s i * F i y ≤ dist x y := by
  rcases hs i with h | h
  · simpa [h] using hF i x y
  · simp only [h, neg_mul, one_mul]
    linarith [hF i y x, dist_comm x y]

variable [Nonempty ι]

omit [Fintype M] in
theorem average_lip (hF : ∀ i, UnitLip (F i)) (hs : Sign s) :
    UnitLip (average F s) := by
  intro x y
  have hp : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  rw [average, average, ← sub_div, div_le_iff₀ hp, ← sum_sub_distrib]
  simpa [mul_comm] using sum_le_sum (s := univ)
    (fun i _ => sign_lip hF hs x y i)

omit [MetricSpace M] in
theorem average_optimal (hc : ∀ i u, value a u (F i) = u i) (hs : Sign s) :
    value a s (average F s) = 1 := by
  have hp : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  simp only [value, average, ← mul_div_assoc, ← sum_div, mul_sum]
  rw [div_eq_iff hp.ne', sum_comm]
  calc
    _ = ∑ i, s i * value a s (F i) := by
      refine sum_congr rfl fun i _ => ?_
      simp only [value, mul_sum]
      exact sum_congr rfl fun z _ => by ring
    _ = ∑ _ : ι, (1 : ℝ) := by
      refine sum_congr rfl fun i _ => ?_
      rcases hs i with h | h <;> simp [hc, h]
    _ = _ := by simp

omit [Fintype M] in
theorem average_tight {x y : M} (hF : ∀ i, UnitLip (F i)) (hs : Sign s)
    (hxy : average F s x - average F s y = dist x y) :
    (fun i => F i x) - (fun i => F i y) = dist x y • s := by
  have hp : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  rw [average, average, ← sub_div, div_eq_iff hp.ne', ← sum_sub_distrib] at hxy
  have hall := (sum_eq_sum_iff_of_le (s := univ)
      (fun i _ => sign_lip hF hs x y i)).mp (by simpa [mul_comm] using hxy)
  funext i
  specialize hall i (mem_univ _)
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rcases hs i with h | h <;> simp only [h] at hall ⊢ <;> linarith

/-- Every functional has the same weak sign pattern on the cube as some
nonzero row of the weight matrix, allowing ties at the row. -/
theorem Isometric.support [Nonempty M] (ha : Isometric a) (h : ι → ℝ) :
    ∃ z, a z ≠ 0 ∧ ∀ s, Sign s → 0 ≤ (a z ⬝ᵥ s) * (h ⬝ᵥ s) := by
  classical
  obtain ⟨F, hF, hc⟩ := ha.coordinates
  let B := univ.filter (fun z => a z ≠ 0)
  have hn : B.Nonempty := by
    by_contra hb
    have hz (x : M) : a x = 0 := by
      by_contra hne
      exact hb ⟨x, mem_filter.mpr ⟨mem_univ _, hne⟩⟩
    obtain ⟨i⟩ := ‹Nonempty ι›
    simpa [value, hz] using hc i (fun _ => 1)
  let v : M → ι → ℝ := fun z i => F i z
  obtain ⟨z, hz, hmax⟩ := B.exists_max_image (fun z => h ⬝ᵥ v z) hn
  have pos (s : ι → ℝ) (hs : Sign s) (hpos : 0 < a z ⬝ᵥ s) : 0 ≤ h ⬝ᵥ s := by
    obtain ⟨w, hw, hne, hfw⟩ := ha.incoming hs (average_lip hF hs)
      (average_optimal hc hs) hpos
    have hv : v z - v w = dist z w • s := average_tight hF hs hfw
    have hp : 0 < dist z w := dist_pos.mpr hne.symm
    have he : 0 ≤ h ⬝ᵥ (v z - v w) := by
      rw [dotProduct_sub]
      exact sub_nonneg.mpr (hmax w (mem_filter.mpr ⟨mem_univ _, hw⟩))
    rw [hv, dotProduct_smul, smul_eq_mul] at he
    exact nonneg_of_mul_nonneg_right he hp
  refine ⟨z, (mem_filter.mp hz).2, fun s hs => ?_⟩
  rcases lt_trichotomy 0 (a z ⬝ᵥ s) with hp | h0 | hn
  · exact mul_nonneg hp.le (pos s hs hp)
  · rw [← h0, zero_mul]
  · have hh := pos (-s) hs.neg (by simpa using hn)
    exact mul_nonneg_of_nonpos_of_nonpos hn.le (by simpa using hh)

end
end Cube
