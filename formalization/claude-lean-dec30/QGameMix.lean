import QGameCore

namespace QGameMix

open QGameCore

/-- The trivial positive triple. -/
theorem pos_zero : Pos 0 0 0 := by
  unfold Pos
  norm_num

/-- Indicator sum (helper). -/
theorem sum_ind {I : Type} [Fintype I] [DecidableEq I] (k : I) (a : ℝ) :
    ∑ l, (if l = k then a else 0) = a := by
  rw [Finset.sum_eq_single k]
  · simp
  · intro b _ hb
    simp [hb]
  · intro h
    exact absurd (Finset.mem_univ k) h

/-- Weighted indicator sum (helper). -/
theorem sum_ind_mul {I : Type} [Fintype I] [DecidableEq I] (k : I) (a : ℝ) (F : I → ℝ) :
    ∑ l, F l * (if l = k then a else 0) = F k * a := by
  rw [Finset.sum_eq_single k]
  · simp
  · intro b _ hb
    simp [hb]
  · intro h
    exact absurd (Finset.mem_univ k) h

/-- Scope: mixing over an arbitrary finite index type J. If m ≥ 0 sums to 1,
|u| ≤ ∑ m j * w j, and every positive-weight component j is playable at
(w j, t j), then (u, ∑ m j * t j) is playable. Zero-weight components use
zero arrays; no inhabitant of I or J is assumed. -/
theorem play_mix {I J : Type} [Fintype I] [Fintype J] (u : ℝ) (f g : I → ℝ)
    (w t m : J → ℝ) (hm0 : ∀ j, 0 ≤ m j) (hm1 : ∑ j, m j = 1)
    (hu : |u| ≤ ∑ j, m j * w j)
    (h : ∀ j, 0 < m j → play (w j) f g (t j)) :
    play u f g (∑ j, m j * t j) := by
  classical
  have hc : ∀ j, ∃ P Q H : I → ℝ, (∀ i, Pos (P i) (Q i) (H i)) ∧
      m j * ∑ i, P i = m j ∧ m j * ∑ i, Q i = m j ∧
      m j * ∑ i, H i = m j * w j ∧ m j * t j ≤ m j * score f g P Q := by
    intro j
    rcases lt_or_eq_of_le (hm0 j) with hp | hz
    · obtain ⟨P, Q, H, hL, hs⟩ := h j hp
      unfold Law at hL
      obtain ⟨hpos, hP, hQ, hH⟩ := hL
      refine ⟨P, Q, H, hpos, ?_, ?_, ?_, mul_le_mul_of_nonneg_left hs (hm0 j)⟩
      · rw [hP, mul_one]
      · rw [hQ, mul_one]
      · rw [hH]
    · refine ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => pos_zero, ?_, ?_, ?_, ?_⟩
      all_goals (rw [← hz]; simp)
  choose P Q H hpos hP hQ hH hs using hc
  have hW : |u| ≤ |∑ j, m j * w j| := le_trans hu (le_abs_self _)
  refine play_mono ?_ hW (le_refl (∑ j, m j * t j))
  unfold play Law
  refine ⟨fun i => ∑ j, m j * P j i, fun i => ∑ j, m j * Q j i,
    fun i => ∑ j, m j * H j i, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i
    exact pos_sum Finset.univ (fun j => m j * P j i) (fun j => m j * Q j i)
      (fun j => m j * H j i) (fun j _ => pos_smul (hm0 j) (hpos j i))
  · show ∑ i, ∑ j, m j * P j i = 1
    rw [Finset.sum_comm]
    calc ∑ j, ∑ i, m j * P j i = ∑ j, m j * ∑ i, P j i :=
          Finset.sum_congr rfl (fun j _ => by rw [Finset.mul_sum])
      _ = ∑ j, m j := Finset.sum_congr rfl (fun j _ => hP j)
      _ = 1 := hm1
  · show ∑ i, ∑ j, m j * Q j i = 1
    rw [Finset.sum_comm]
    calc ∑ j, ∑ i, m j * Q j i = ∑ j, m j * ∑ i, Q j i :=
          Finset.sum_congr rfl (fun j _ => by rw [Finset.mul_sum])
      _ = ∑ j, m j := Finset.sum_congr rfl (fun j _ => hQ j)
      _ = 1 := hm1
  · show ∑ i, ∑ j, m j * H j i = ∑ j, m j * w j
    rw [Finset.sum_comm]
    calc ∑ j, ∑ i, m j * H j i = ∑ j, m j * ∑ i, H j i :=
          Finset.sum_congr rfl (fun j _ => by rw [Finset.mul_sum])
      _ = ∑ j, m j * w j := Finset.sum_congr rfl (fun j _ => hH j)
  · show ∑ j, m j * t j ≤ ∑ i, (f i * ∑ j, m j * P j i + g i * ∑ j, m j * Q j i)
    have key : ∀ i, f i * ∑ j, m j * P j i + g i * ∑ j, m j * Q j i
        = ∑ j, m j * (f i * P j i + g i * Q j i) := by
      intro i
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    calc ∑ j, m j * t j ≤ ∑ j, m j * score f g (P j) (Q j) :=
          Finset.sum_le_sum (fun j _ => hs j)
      _ = ∑ j, ∑ i, m j * (f i * P j i + g i * Q j i) :=
          Finset.sum_congr rfl (fun j _ => by unfold score; rw [Finset.mul_sum])
      _ = ∑ i, ∑ j, m j * (f i * P j i + g i * Q j i) := Finset.sum_comm
      _ = ∑ i, (f i * ∑ j, m j * P j i + g i * ∑ j, m j * Q j i) :=
          Finset.sum_congr rfl (fun i _ => (key i).symm)

/-- Scope: direct two-guess realization. Neither i ≠ j nor |w| ≤ 1 is needed
(|w| ≤ 1 follows from the two Pos hypotheses); for i = j it gives the
singleton guess with total mass 1. -/
theorem play_two {I : Type} [Fintype I] [DecidableEq I] (w : ℝ) (f g : I → ℝ)
    (i j : I) (x y c : ℝ) (h1 : Pos x y c) (h2 : Pos (1-x) (1-y) (w-c)) :
    play w f g (f i*x + g i*y + f j*(1-x) + g j*(1-y)) := by
  have hind : ∀ (a b d : ℝ) (k l : I), Pos a b d →
      Pos (if l = k then a else 0) (if l = k then b else 0) (if l = k then d else 0) := by
    intro a b d k l h
    split_ifs
    · exact h
    · exact pos_zero
  unfold play Law
  refine ⟨fun l => (if l = i then x else 0) + (if l = j then 1-x else 0),
    fun l => (if l = i then y else 0) + (if l = j then 1-y else 0),
    fun l => (if l = i then c else 0) + (if l = j then w-c else 0), ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro l
    exact pos_add (hind x y c i l h1) (hind (1-x) (1-y) (w-c) j l h2)
  · show ∑ l, ((if l = i then x else 0) + (if l = j then 1-x else 0)) = 1
    rw [Finset.sum_add_distrib, sum_ind, sum_ind]
    ring
  · show ∑ l, ((if l = i then y else 0) + (if l = j then 1-y else 0)) = 1
    rw [Finset.sum_add_distrib, sum_ind, sum_ind]
    ring
  · show ∑ l, ((if l = i then c else 0) + (if l = j then w-c else 0)) = w
    rw [Finset.sum_add_distrib, sum_ind, sum_ind]
    ring
  · show f i*x + g i*y + f j*(1-x) + g j*(1-y) ≤
      ∑ l, (f l * ((if l = i then x else 0) + (if l = j then 1-x else 0))
        + g l * ((if l = i then y else 0) + (if l = j then 1-y else 0)))
    apply le_of_eq
    simp only [mul_add, Finset.sum_add_distrib]
    rw [sum_ind_mul i x f, sum_ind_mul j (1-x) f, sum_ind_mul i y g,
      sum_ind_mul j (1-y) g]
    ring

/-- Scope: converse for distinct guesses. Any law whose marginals P, Q vanish
outside {i, j} (i ≠ j) has x = P i, y = Q i, c = H i satisfying both Pos
conditions, and its score is the two-guess score. -/
theorem law_two_support {I : Type} [Fintype I] {w : ℝ} {P Q H : I → ℝ}
    (f g : I → ℝ) (i j : I) (hij : i ≠ j) (hL : Law w P Q H)
    (hsupp : ∀ k, k ≠ i → k ≠ j → P k = 0 ∧ Q k = 0) :
    Pos (P i) (Q i) (H i) ∧ Pos (1 - P i) (1 - Q i) (w - H i) ∧
    score f g P Q = f i * P i + g i * Q i + f j * (1 - P i) + g j * (1 - Q i) := by
  unfold Law at hL
  obtain ⟨hpos, hP, hQ, hH⟩ := hL
  have hH0 : ∀ k, k ≠ i → k ≠ j → H k = 0 := by
    intro k hki hkj
    obtain ⟨hp0, hq0⟩ := hsupp k hki hkj
    have hk := hpos k
    unfold Pos at hk
    obtain ⟨_, _, h3⟩ := hk
    rw [hp0, hq0] at h3
    nlinarith [sq_nonneg (H k)]
  have two : ∀ F : I → ℝ, (∀ k, k ≠ i → k ≠ j → F k = 0) → ∑ k, F k = F i + F j := by
    intro F hF
    exact Finset.sum_eq_add i j hij (fun c _ hc => hF c hc.1 hc.2)
      (fun h => absurd (Finset.mem_univ i) h) (fun h => absurd (Finset.mem_univ j) h)
  have ePj : P j = 1 - P i := by
    have := two P (fun k a b => (hsupp k a b).1)
    linarith
  have eQj : Q j = 1 - Q i := by
    have := two Q (fun k a b => (hsupp k a b).2)
    linarith
  have eHj : H j = w - H i := by
    have := two H hH0
    linarith
  refine ⟨hpos i, ?_, ?_⟩
  · rw [← ePj, ← eQj, ← eHj]
    exact hpos j
  · have hside : ∀ k, k ≠ i → k ≠ j → f k * P k + g k * Q k = 0 := by
      intro k a b
      obtain ⟨h1, h2⟩ := hsupp k a b
      rw [h1, h2]
      ring
    have hs : ∑ k, (f k * P k + g k * Q k)
        = (f i * P i + g i * Q i) + (f j * P j + g j * Q j) := two _ hside
    show ∑ k, (f k * P k + g k * Q k) = _
    rw [hs, ePj, eQj]
    ring

/-- Scope: singleton case i = j, forward direction (|w| ≤ 1 suffices). -/
theorem play_single {I : Type} [Fintype I] (w : ℝ) (f g : I → ℝ) (i : I)
    (hw : |w| ≤ 1) : play w f g (f i + g i) :=
  play_const w f g i hw

/-- Scope: singleton case i = j, converse. A law with P, Q supported on {i}
has P i = Q i = 1, H i = w, |w| ≤ 1, and score f i + g i. -/
theorem law_single_support {I : Type} [Fintype I] {w : ℝ} {P Q H : I → ℝ}
    (f g : I → ℝ) (i : I) (hL : Law w P Q H)
    (hsupp : ∀ k, k ≠ i → P k = 0 ∧ Q k = 0) :
    P i = 1 ∧ Q i = 1 ∧ H i = w ∧ |w| ≤ 1 ∧ score f g P Q = f i + g i := by
  have habs := law_abs_le hL
  unfold Law at hL
  obtain ⟨hpos, hP, hQ, hH⟩ := hL
  have hH0 : ∀ k, k ≠ i → H k = 0 := by
    intro k hki
    obtain ⟨hp0, hq0⟩ := hsupp k hki
    have hk := hpos k
    unfold Pos at hk
    obtain ⟨_, _, h3⟩ := hk
    rw [hp0, hq0] at h3
    nlinarith [sq_nonneg (H k)]
  have one : ∀ F : I → ℝ, (∀ k, k ≠ i → F k = 0) → ∑ k, F k = F i := by
    intro F hF
    exact Finset.sum_eq_single i (fun b _ hb => hF b hb)
      (fun h => absurd (Finset.mem_univ i) h)
  have eP : P i = 1 := by
    rw [← one P (fun k a => (hsupp k a).1)]
    exact hP
  have eQ : Q i = 1 := by
    rw [← one Q (fun k a => (hsupp k a).2)]
    exact hQ
  have eH : H i = w := by
    rw [← one H hH0]
    exact hH
  refine ⟨eP, eQ, eH, habs, ?_⟩
  have hside : ∀ k, k ≠ i → f k * P k + g k * Q k = 0 := by
    intro k a
    obtain ⟨h1, h2⟩ := hsupp k a
    rw [h1, h2]
    ring
  have hs : ∑ k, (f k * P k + g k * Q k) = f i * P i + g i * Q i := one _ hside
  show ∑ k, (f k * P k + g k * Q k) = _
  rw [hs, eP, eQ]
  ring

end QGameMix

#print axioms QGameMix.play_mix
#print axioms QGameMix.play_two
#print axioms QGameMix.law_two_support
#print axioms QGameMix.play_single
#print axioms QGameMix.law_single_support
