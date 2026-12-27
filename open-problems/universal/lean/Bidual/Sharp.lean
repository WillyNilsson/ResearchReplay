import Bidual.Compact

/-!
# The sharp factor three

The weighted test bounds the least separation at distance a+5s when
the upper control is given at a and s. The coarse lower bound follows
by letting a=s tend to infinity.
-/
noncomputable section
open Filter Topology TopologicalSpace
namespace Bidual.Obstruction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SeparableSpace (StrongDual ℝ (StrongDual ℝ E))]

theorem weighted (f : X → E) {s a L A B K : ℝ} (hs : 0 ≤ s) (ha : s ≤ a)
    (hK : ∀ x : X, dist x 0 ≤ 2*s → dist (f x) (f 0) ≤ K)
    (hA : ∀ x y, dist x y ≤ a → dist (f x) (f y) ≤ A)
    (hB : ∀ x y, dist x y ≤ s → dist (f x) (f y) ≤ B)
    (hL : ∀ x y, dist x y = a + 5*s → L ≤ dist (f x) (f y)) :
    L ≤ A + B := by
  by_contra! h
  let v (P : Signs) (m : ℕ) := f (middle P s m) - f 0
  have hv (P : Signs) (m : ℕ) : ‖v P m‖ ≤ K := by
    rw [show v P m = f (middle P s m) - f 0 from rfl,← dist_eq_norm]
    exact hK _ (middle_bound P hs _)
  choose z hz using fun P => to_second (v P) (hv P)
  obtain ⟨P,Q,i,hi,hz'⟩ := close z (sub_pos.mpr h)
  let x (n : ℕ) := outer P s a i n
  let y (n : ℕ) := outer Q s s i n
  choose g hg hr using fun n => norming (f (x n)) (f (y n))
  obtain ⟨w,hw,ht⟩ := compact_limit g hg
  have hh (m : ℕ) (hm : i ≤ m) : L - (A+B) ≤ w (v P m) - w (v Q m) := by
    apply ge_of_tendsto ((ht _).sub (ht _))
    filter_upwards [large m] with n hn
    have H1 := (edge _ _ (g n) (hg n)).trans (hA (x n) (middle P s m)
      (outer_near P hs ha hm hn))
    have H2 := (edge _ _ (g n) (hg n)).trans (hB (middle Q s m) (y n)
      (by rw [dist_comm]; exact outer_near Q hs le_rfl hm hn))
    have H3 := hL _ _ (show dist (x n) (y n) = _ from outer_far hi hs ha n)
    unfold v
    rw [map_sub,map_sub]
    linarith [hr n]
  have hw' : L - (A+B) ≤ z P w - z Q w :=
    ge_of_tendsto ((hz P w).sub (hz Q w)) (by filter_upwards [large i] with m hm using hh m hm)
  have he : z P w - z Q w ≤ dist (z P) (z Q) := by
    rw [dist_eq_norm (z P) (z Q),← ContinuousLinearMap.sub_apply]
    apply (le_abs_self _).trans
    rw [← Real.norm_eq_abs]
    exact ((z P-z Q).le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) hw)
  exact (not_le.mpr hz') (hw'.trans he)

theorem coarse_sharp (f : X → E) {a b C : ℝ} (hb : 0 ≤ b)
    (hl : ∀ x y, a * dist x y - C ≤ dist (f x) (f y))
    (hu : ∀ x y, dist (f x) (f y) ≤ b * dist x y + C) :
    3 * a ≤ b := by
  have ht (s : ℝ) (hs : 0 ≤ s) : a * (s + 5*s) - C ≤ (b*s+C) + (b*s+C) := by
    have h (t : ℝ) (x y : X) (hxy : dist x y ≤ t) : dist (f x) (f y) ≤ b*t+C :=
      (hu x y).trans (add_le_add_left (mul_le_mul_of_nonneg_left hxy hb) _)
    refine weighted f hs le_rfl (fun x => h (2*s) x 0) (h s) (h s) ?_
    intro x y he
    rw [← he]
    exact hl _ _
  by_contra! hn
  obtain ⟨n,hn'⟩ := exists_nat_gt (3*C / (2*(3*a-b)))
  have hh := (div_lt_iff₀ (by linarith : 0 < 2*(3*a-b))).mp hn'
  linarith [ht n (by positivity)]

end Bidual.Obstruction

