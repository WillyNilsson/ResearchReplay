import LpO.Interval
import LpO.Obstruction

/-!
# Baudier and Lancien, Problem 24
The source is real Lp on the Lebesgue unit interval.
The target is the usual countable real sequence space.
-/
open MeasureTheory
open scoped ENNReal unitInterval
namespace LpO

variable {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

theorem interval_sphere (hq : 2 ≤ q.toReal) (h : 4 - 4/q.toReal < p.toReal)
    (f : IntervalLp p → Seq q) {s C : ℝ} (hs : 0 < s)
    (hc : ∀ x y, dist x y ≤ s → dist (f x) (f y) ≤ C)
    {t ε : ℝ} (ht : 0 < t) (hε : 0 < ε) :
    ∃ x y, dist x y = t ∧ dist (f x) (f y) ≤ 2*C+ε :=
  sphere hq h (interval_strips (by linarith [source_gt_two hq h])) f hs hc ht hε

theorem uniform_collapse (hq : 2 ≤ q.toReal) (h : 4 - 4/q.toReal < p.toReal)
    (f : IntervalLp p → Seq q) (hf : UniformContinuous f)
    {t ε : ℝ} (ht : 0 < t) (hε : 0 < ε) :
    ∃ x y, dist x y = t ∧ dist (f x) (f y) < ε := by
  obtain ⟨s,hs,hh⟩ := Metric.uniformContinuous_iff.mp hf (ε/4) (show 0 < ε/4 by positivity)
  have hc (x y) (hxy : dist x y ≤ s/2) : dist (f x) (f y) ≤ ε/4 :=
    (hh (lt_of_le_of_lt hxy (by linarith))).le
  obtain ⟨x,y,hxy,he⟩ := interval_sphere hq h f (by positivity) hc ht
    (by positivity : 0 < ε/4)
  exact ⟨x,y,hxy,by linarith⟩

theorem mixed (hq : 2 ≤ q.toReal) (h : 4 - 4/q.toReal < p.toReal)
    (f : IntervalLp p → Seq q) : ¬ Coarse f :=
  obstruction hq h (interval_strips (by linarith [source_gt_two hq h])) f

theorem problem24 (hp : 2 < p.toReal)
    (f : Lp ℝ p (volume : Measure I) → lp (fun _ : ℕ ↦ ℝ) p) : ¬ Coarse f :=
  mixed hp.le (diagonal_gain hp) f

end LpO
