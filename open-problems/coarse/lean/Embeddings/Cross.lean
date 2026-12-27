import Embeddings.Profile

/-!
# Comparing arbitrary resolutions in ℓ¹
-/
noncomputable section
open Filter Topology
namespace Coarse

variable {I Y : Type*} [NormedAddCommGroup Y]

/-- At every sufficiently fine resolution the two successive profiles
have small image distance in the iterated ultrafilter. -/
def Concentrates (f : B → Y) : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ n in (atTop : Filter ℕ),
      ∀ᶠ x in law n, ∀ᶠ y in law n, ‖f (point x) - f (point y)‖ < ε

/-- Different resolutions can be compared when the target is ℓ¹. -/
lemma cross {f : B → One I} (hf : UniformContinuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ k ≥ N, ∀ l ≥ N,
      ∀ᶠ x in law k, ∀ᶠ y in law l, ‖f (point x) - f (point y)‖ < ε := by
  obtain ⟨M, hM⟩ := ball_bounded hf
  obtain ⟨δ, hδ, he⟩ := Metric.uniformContinuous_iff.mp hf (ε/2) (by positivity)
  have he' : ∀ᶠ k : ℕ in (atTop : Filter ℕ), k > 0 ∧ 1 / (k : ℝ) < δ / 4 :=
    (eventually_gt_atTop 0).and
      ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds (by positivity)))
  obtain ⟨N, hN⟩ := eventually_atTop.1 he'
  refine ⟨N, fun k hk l hl => ?_⟩
  by_contra hn
  simp only [← Ultrafilter.eventually_not, not_lt] at hn
  have hh : Far (f ∘ point) (ε/2) (law k) (law l) := ⟨ε, by linarith, hn⟩
  obtain ⟨hk',hsk⟩ := hN k hk
  obtain ⟨hl',hsl⟩ := hN l hl
  obtain ⟨x,y,hx,hy,hxy,hfar⟩ :=
    expose (f := f ∘ point) (M := M) (fun u => hM (point u))
      hk' hl' hsk.le hsl.le k l [] [] (by simp) (by simp)
      (by intro i; simp [count]; positivity) hh
  have hnear := he (lt_of_le_of_lt (point_near hk' hl' hx hy (by positivity) hxy)
    (by linarith))
  rw [dist_eq_norm] at hnear
  exact hnear.not_ge hfar.le

lemma concentrates_one {f : B → One I} (hf : UniformContinuous f) : Concentrates f := by
  intro ε hε
  obtain ⟨N, hN⟩ := cross hf hε
  exact eventually_atTop.2 ⟨N, fun n hn => hN n hn n hn⟩

lemma diameter_collapse {f : B → Y} (hf : Concentrates f) {ε : ℝ} (hε : 0 < ε) :
    ∃ x y : B, dist x y = 2 ∧ dist (f x) (f y) < ε := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hf ε hε)
  obtain ⟨x, hx, hx'⟩ :=
    ((point_far (n := N+1) (by omega)).and (hN (3*(N+1)) (by omega))).exists
  obtain ⟨y, hy, hy'⟩ := (hx.and hx').exists
  exact ⟨point x, point y, hy, by rw [dist_eq_norm]; exact hy'⟩

end Coarse
