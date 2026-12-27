import Layers.SharpLevel
import Layers.UnitBand
import Layers.Discrete

/-!
Sharp distortion of a bounded level into a stable metric and into a
reflexive space. The attaining norm is a graph norm on a Hilbert space.
-/
noncomputable section
namespace Layers

variable {k : ℕ}

def control (f : Level k → Level k → ℝ) (a b : ℝ) : Prop :=
  ∀ x y, a * dist x y ≤ f x y ∧ f x y ≤ b * dist x y

theorem stable_cost {Y : Type*} [MetricSpace Y]
    (hd : Kalton.StableU (dist : Y → Y → ℝ)) (f : Level k → Y)
    {a b : ℝ} (hb : 0 ≤ b) (h : control (fun x y => dist (f x) (f y)) a b) :
    a * k ≤ b := by
  by_contra! hle
  obtain ⟨x,y,hk,hxy⟩ := stable_level hd f (M := b*k) (fun i j =>
    (h i j).2.trans (mul_le_mul_of_nonneg_left (level_le i j) hb))
    (L := b) (fun i j hi => (h i j).2.trans (by simpa using mul_le_mul_of_nonneg_left hi hb)) hle
  exact hxy.not_ge (hk ▸ (h x y).1)

theorem reflexive_cost {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hr : Kalton.ReflexiveSpace E) (f : Level k → E)
    {a b : ℝ} (hb : 0 ≤ b) (h : control (fun x y => dist (f x) (f y)) a b) :
    a * k ≤ 2*b := by
  by_contra! hle
  obtain ⟨x,y,hk,hxy⟩ := reflexive_level hr f (M := b*k) (fun i j =>
    (h i j).2.trans (mul_le_mul_of_nonneg_left (level_le i j) hb))
    (L := b) (fun i j hi => (h i j).2.trans (by simpa using mul_le_mul_of_nonneg_left hi hb)) hle
  exact hxy.not_ge (hk ▸ (h x y).1)

theorem stable_attained (hk : 0 < k) :
    ∃ m : MetricSpace (Level k), Kalton.StableU (Kalton.distance m) ∧
      control (Kalton.distance m) (1/(k:ℝ)) 1 := by
  classical
  refine ⟨discrete (Level k), flat_stable, ?_⟩
  intro i j
  change _ ≤ flat i j ∧ flat i j ≤ _
  by_cases he : i = j
  · simp [he,flat]
  have hp : (0:ℝ) < k := by exact_mod_cast hk
  have hh : 1 / (k:ℝ) * dist i j ≤ 1 / (k:ℝ) * k :=
    mul_le_mul_of_nonneg_left (level_le i j) (by positivity)
  rw [div_mul_cancel₀ _ hp.ne'] at hh
  simpa [flat, he] using And.intro hh (level_sep he)

def truncated (k : ℕ) : UnitBand.Scores (Level k) where
  d x y := max 1 (2 / (k:ℝ) * dist x y)
  symm x y := by rw [dist_comm]
  lo _ _ := le_max_left _ _
  hi x y := by
    refine max_le (by norm_num) ?_
    by_cases hz : k = 0
    · simp [hz]
    have hk : (0:ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz)
    have hh := mul_le_mul_of_nonneg_left (level_le x y) (show 0 ≤ 2 / (k:ℝ) by positivity)
    rwa [div_mul_cancel₀ _ hk.ne'] at hh

theorem reflexive_attained (hk : 2 ≤ k) :
    Kalton.ReflexiveSpace (UnitBand.Space (truncated k)) ∧
    CompleteSpace (UnitBand.Space (truncated k)) ∧
    ∃ f : Level k → UnitBand.Space (truncated k),
      control (fun x y => dist (f x) (f y)) (2 / (k:ℝ)) 1 := by
  classical
  refine ⟨UnitBand.refl _,UnitBand.complete _,UnitBand.copy _,?_⟩
  intro i j
  by_cases he : i = j
  · simp [he]
  dsimp only
  rw [UnitBand.realize (truncated k) he, one_mul]
  have hp : (2:ℝ) ≤ k := by exact_mod_cast hk
  exact ⟨le_max_right _ _,max_le (level_sep he) (mul_le_of_le_one_left dist_nonneg
    ((div_le_iff₀ (by linarith : (0:ℝ) < k)).mpr (by linarith)))⟩

end Layers
