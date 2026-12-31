import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace MarkovMiddle

/-- Scope: a finite sequence `f 0, …, f n` in an arbitrary metric space with
diameter at least `u > 0` and successive steps at most `s = u/8`.
Conclusion: the first index `a` with `dist (f 0) (f a) ≥ s` and the last index `b`
with `dist (f n) (f b) ≥ s` both exist (as characterised by first/last-crossing
properties), satisfy `a ≤ b ≤ n` (coincidence allowed), and the closed middle
interval `[a, b]` contains a pair at distance at least `u - 6s`. -/
theorem middle_interval {X : Type*} [MetricSpace X] (f : ℕ → X) (n : ℕ) (u : ℝ)
    (hu : 0 < u)
    (hdiam : ∃ i j, i ≤ n ∧ j ≤ n ∧ u ≤ dist (f i) (f j))
    (hstep : ∀ k, k < n → dist (f k) (f (k + 1)) ≤ u / 8) :
    ∃ a b, a ≤ b ∧ b ≤ n ∧
      (u / 8 ≤ dist (f 0) (f a) ∧ ∀ k, k < a → dist (f 0) (f k) < u / 8) ∧
      (u / 8 ≤ dist (f n) (f b) ∧ ∀ k, b < k → k ≤ n → dist (f n) (f k) < u / 8) ∧
      ∃ i j, a ≤ i ∧ i ≤ b ∧ a ≤ j ∧ j ≤ b ∧ u - 6 * (u / 8) ≤ dist (f i) (f j) := by
  classical
  obtain ⟨i, j, hi, hj, hij⟩ := hdiam
  have hex1 : ∃ a, a ≤ n ∧ u / 8 ≤ dist (f 0) (f a) := by
    by_contra h
    push_neg at h
    linarith [h i hi, h j hj, dist_triangle (f i) (f 0) (f j), dist_comm (f i) (f 0)]
  have hex2 : ∃ t, t ≤ n ∧ u / 8 ≤ dist (f n) (f (n - t)) := by
    by_contra h
    push_neg at h
    have h1 := h (n - i) (by omega)
    have h2 := h (n - j) (by omega)
    rw [Nat.sub_sub_self hi] at h1
    rw [Nat.sub_sub_self hj] at h2
    linarith [dist_triangle (f i) (f n) (f j), dist_comm (f i) (f n)]
  obtain ⟨a, ⟨han, ha⟩, hamin⟩ : ∃ a, (a ≤ n ∧ u / 8 ≤ dist (f 0) (f a)) ∧
      ∀ k, k < a → dist (f 0) (f k) < u / 8 := by
    refine ⟨Nat.find hex1, Nat.find_spec hex1, fun k hk => ?_⟩
    have := Nat.find_min hex1 hk
    by_contra hc
    push_neg at hc
    exact this ⟨le_trans hk.le (Nat.find_spec hex1).1, hc⟩
  obtain ⟨b, hbn, hb, hbmax⟩ : ∃ b, b ≤ n ∧ u / 8 ≤ dist (f n) (f b) ∧
      ∀ k, b < k → k ≤ n → dist (f n) (f k) < u / 8 := by
    refine ⟨n - Nat.find hex2, Nat.sub_le _ _, (Nat.find_spec hex2).2, fun k hk1 hk2 => ?_⟩
    have hlt : n - k < Nat.find hex2 := by omega
    have := Nat.find_min hex2 hlt
    have e : n - (n - k) = k := by omega
    by_contra hc
    push_neg at hc
    exact this ⟨by omega, by rw [e]; exact hc⟩
  have hs0 : 0 < u / 8 := by linarith
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [dist_self] at ha
    linarith
  have hA : dist (f 0) (f a) < 2 * (u / 8) := by
    have h1 := hamin (a - 1) (by omega)
    have h2 := hstep (a - 1) (by omega)
    have e : a - 1 + 1 = a := by omega
    rw [e] at h2
    linarith [dist_triangle (f 0) (f (a - 1)) (f a)]
  have hbn' : b < n := by
    rcases lt_or_eq_of_le hbn with h | h
    · exact h
    · rw [h, dist_self] at hb
      linarith
  have hB : dist (f n) (f b) < 2 * (u / 8) := by
    have h1 := hbmax (b + 1) (by omega) (by omega)
    have h2 := hstep b hbn'
    linarith [dist_triangle (f n) (f (b + 1)) (f b), dist_comm (f b) (f (b + 1))]
  have hab : a ≤ b := by
    by_contra hlt
    push_neg at hlt
    have h1 := hamin b hlt
    have h2 := hbmax (b + 1) (by omega) (by omega)
    have h3 := hstep b (by omega)
    have h0n : dist (f 0) (f n) < 3 * (u / 8) := by
      linarith [dist_triangle4 (f 0) (f b) (f (b + 1)) (f n), dist_comm (f (b + 1)) (f n)]
    have hclose : ∀ k, k ≤ n → dist (f 0) (f k) < 4 * (u / 8) := by
      intro k hk
      rcases Nat.lt_or_ge k a with h | h
      · linarith [hamin k h]
      · have := hbmax k (by omega) hk
        linarith [dist_triangle (f 0) (f n) (f k)]
    linarith [hclose i hi, hclose j hj, dist_triangle (f i) (f 0) (f j), dist_comm (f i) (f 0)]
  have hproj : ∀ k, k ≤ n → ∃ k', a ≤ k' ∧ k' ≤ b ∧ dist (f k) (f k') ≤ 3 * (u / 8) := by
    intro k hk
    rcases Nat.lt_or_ge k a with h | h
    · refine ⟨a, le_refl _, hab, ?_⟩
      have := hamin k h
      linarith [dist_triangle (f k) (f 0) (f a), dist_comm (f k) (f 0)]
    · rcases Nat.lt_or_ge b k with h' | h'
      · refine ⟨b, hab, le_refl _, ?_⟩
        have := hbmax k h' hk
        linarith [dist_triangle (f k) (f n) (f b), dist_comm (f k) (f n)]
      · exact ⟨k, h, h', by rw [dist_self]; linarith⟩
  obtain ⟨i', hi1, hi2, hdi⟩ := hproj i hi
  obtain ⟨j', hj1, hj2, hdj⟩ := hproj j hj
  refine ⟨a, b, hab, hbn, ⟨ha, hamin⟩, ⟨hb, hbmax⟩, i', j', hi1, hi2, hj1, hj2, ?_⟩
  linarith [dist_triangle4 (f i) (f i') (f j') (f j), dist_comm (f j) (f j')]

end MarkovMiddle

#print axioms MarkovMiddle.middle_interval
