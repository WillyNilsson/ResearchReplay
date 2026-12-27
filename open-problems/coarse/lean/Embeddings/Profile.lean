import Embeddings.Ball
import Embeddings.Tuples

/-!
# The source space and its triangular profiles

The source is presented as a countable closed span in ℓ∞. Nonempty tuples
give finitely supported vectors. Singletons already give the negatives of
the initial-segment indicators. We send the empty tuple to zero.
-/
noncomputable section
open Filter Topology TopologicalSpace Set
open scoped ENNReal
namespace Coarse

def profile (t : ℝ) : ℝ := 1 - |3*t - 2|

lemma profile_le {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) : |profile t| ≤ 1 := by
  unfold profile
  have ha : |3*t - 2| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  exact abs_le.mpr ⟨by linarith, by linarith [abs_nonneg (3*t - 2)]⟩

lemma profile_lip (s t : ℝ) : |profile s - profile t| ≤ 3 * |s - t| := by
  unfold profile
  rw [sub_sub_sub_cancel_left, abs_sub_comm]
  apply (abs_abs_sub_abs_le_abs_sub _ _).trans
  rw [sub_sub_sub_cancel_right, ← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]

def value (x : Seq) (i : ℕ) : ℝ :=
  if x.length = 0 then 0 else profile ((count x i : ℝ) / x.length)

lemma value_le (x : Seq) (i : ℕ) : ‖value x i‖ ≤ 1 := by
  rw [value, Real.norm_eq_abs]
  split
  · simp
  · rename_i h
    apply profile_le (by positivity)
    rw [div_le_one (by positivity : 0 < (x.length : ℝ))]
    exact_mod_cast count_le x i

abbrev BoundedSeq := lp (fun _ : ℕ => ℝ) ∞

def vec (x : Seq) : BoundedSeq :=
  ⟨value x, memℓp_infty ⟨1, by rintro _ ⟨i,rfl⟩; exact value_le x i⟩⟩

def source : Submodule ℝ BoundedSeq := (Submodule.span ℝ (range vec)).topologicalClosure

abbrev X := ↥source
abbrev B := UnitBall X

instance source_sep : SeparableSpace X := span_sep vec
instance source_complete : CompleteSpace X := span_complete vec

def point (x : Seq) : B :=
  ⟨⟨vec x, (Submodule.le_topologicalClosure _)
    (Submodule.subset_span (mem_range_self x))⟩,
    lp.norm_le_of_forall_le (by norm_num) (value_le x)⟩

lemma point_dist (x y : Seq) : dist (point x) (point y) = ‖vec x - vec y‖ := by
  rw [Subtype.dist_eq, dist_eq_norm]
  rfl

lemma point_near {x y : Seq} {k l : ℕ} {τ : ℝ}
    (hk : k > 0) (hl : l > 0) (hx : x.length = k) (hy : y.length = l)
    (hτ : 0 < τ) (h : spread x y k l τ) : dist (point x) (point y) ≤ 3 * τ := by
  rw [point_dist]
  apply lp.norm_le_of_forall_le (by positivity)
  intro i
  change ‖value x i - value y i‖ ≤ 3 * τ
  rw [Real.norm_eq_abs, value, value, hx, hy, if_neg hk.ne', if_neg hl.ne']
  exact (profile_lip _ _).trans (mul_le_mul_of_nonneg_left (h i) (by norm_num))

def law (k : ℕ) : Ultrafilter Seq := run k []

lemma point_far {n : ℕ} (hn : n > 0) :
    ∀ᶠ x in law (3*n), ∀ᶠ y in law (3*n), dist (point x) (point y) = 2 := by
  unfold law
  filter_upwards [run_len (3*n) [], run_attains (3*n) [] (2*n) (by omega)] with x hx h
  obtain ⟨i,hi⟩ := h
  filter_upwards [run_len (3*n) [], run_count (3*n) [] i] with y hy hj
  have hx' : value x i = 1 := by
    have hu : (count x i : ℝ) / x.length = 2 / 3 := by
      simp only [hi, hx, List.length_nil, zero_add, Nat.cast_mul, Nat.cast_ofNat]
      field_simp
    rw [value, if_neg (by omega), hu, profile]
    norm_num
  have hy' : value y i = -1 := by
    rw [value, if_neg (by omega), hj, count, profile]
    norm_num
  apply le_antisymm
  · rw [Subtype.dist_eq, dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith [(point x).property, (point y).property])
  · rw [point_dist]
    have hc := lp.norm_apply_le_norm (by simp) (vec x - vec y) i
    change ‖value x i - value y i‖ ≤ _ at hc
    rw [hx', hy'] at hc
    norm_num at hc
    exact hc

end Coarse
