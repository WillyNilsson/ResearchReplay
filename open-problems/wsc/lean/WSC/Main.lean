import WSC.Local

/-!
# Kalton's Problem 6.4

For any real Banach space, a coarse embedding of the space or a
uniform embedding of its closed unit ball into any reflexive space
forces weak sequential completeness. The same holds for stable targets.
-/
noncomputable section
open Set Filter NormedSpace
namespace WSC
variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MetricSpace Y]

def Coarse {A : Type*} [MetricSpace A] (f : A → Y) : Prop :=
  (∀ a : ℝ, ∃ b : ℝ, ∀ x y, dist x y ≤ a → dist (f x) (f y) ≤ b) ∧
  (∀ b : ℝ, ∃ a : ℝ, ∀ x y, a ≤ dist x y → b ≤ dist (f x) (f y))

abbrev UnitBall (E : Type*) [NormedAddCommGroup E] := ↥(Metric.closedBall (0 : E) 1)

theorem coarse {C : ℝ} (hc : Control Y C) (f : E → Y) (h : Coarse f) :
    SequentiallyComplete E := by
  by_contra hn
  obtain ⟨δ,hδ,ho⟩ := obstruction hn
  obtain ⟨r,hr⟩ := h.1 1
  obtain ⟨a,ha⟩ := h.2 (C*r+1)
  let R := max 1 (a/δ)
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hR' : a ≤ R*δ := (div_le_iff₀ hδ).mp (le_max_right _ _)
  have hh := ho hc f R 1 r (C*r+1) hR zero_lt_one
    (fun x y _ _ he ↦ hr _ _ he.le)
    (fun x y _ _ he ↦ ha _ _ (hR'.trans he))
  linarith

def inside (x : E) (h : ‖x‖ ≤ 1) : UnitBall E :=
  ⟨x,by simpa [Metric.mem_closedBall] using h⟩

def extend (f : UnitBall E → Y) (x : E) : Y :=
  if h : ‖x‖ ≤ 1 then f (inside x h) else f (inside 0 (by simp))

theorem uniform {C : ℝ} (hc : Control Y C) (f : UnitBall E → Y)
    (h : IsUniformEmbedding f) : SequentiallyComplete E := by
  by_contra hn
  obtain ⟨δ,hδ,ho⟩ := obstruction hn
  obtain ⟨_,hu,hv⟩ := Metric.isUniformEmbedding_iff.mp h
  obtain ⟨s,hs,hs'⟩ := hv δ hδ
  let r := s / (|C|+1)
  have hr : 0 < r := by unfold r; positivity
  have hr' : C*r < s := by
    have hh : (|C|+1)*r = s := mul_div_cancel₀ _ (by positivity)
    exact lt_of_lt_of_eq (mul_lt_mul_of_pos_right (by linarith [le_abs_self C]) hr) hh
  obtain ⟨ε,hε,he⟩ := Metric.uniformContinuous_iff.mp hu r hr
  apply hr'.not_ge
  apply ho hc (extend f) 1 ε r s zero_lt_one hε
  · intro x y hx hy hd
    rw [extend,extend,dif_pos hx,dif_pos hy]
    exact (he (a := inside x hx) (b := inside y hy) hd).le
  · intro x y hx hy hd
    rw [extend,extend,dif_pos hx,dif_pos hy]
    rw [one_mul] at hd
    exact le_of_not_gt fun hh ↦ hd.not_gt (hs' hh)

end WSC
