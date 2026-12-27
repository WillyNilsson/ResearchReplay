import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Topology.Ultrafilter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Distances in the target sequence space
We use a coordinatewise compactness argument for bounded sequences.
-/

noncomputable section
open Set Filter Topology
open scoped ENNReal
namespace LpO

abbrev Seq (p : ℝ≥0∞) := lp (fun _ : ℕ ↦ ℝ) p

def Coarse {X Y : Type*} [MetricSpace X] [MetricSpace Y] (f : X → Y) : Prop :=
  (∀ a : ℝ, ∃ b : ℝ, ∀ x y, dist x y ≤ a → dist (f x) (f y) ≤ b) ∧
  (∀ b : ℝ, ∃ a : ℝ, ∀ x y, a ≤ dist x y → b ≤ dist (f x) (f y))

def U := Ultrafilter.of (atTop : Filter ℕ)

theorem tailU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _

theorem finite_limit {g : ℕ → ℝ} {a b : ℝ}
    (h : ∀ i, g i ∈ Icc a b) :
    ∃ t ∈ Icc a b, Tendsto g U (𝓝 t) :=
  isCompact_Icc.ultrafilter_le_nhds (U.map g) (le_principal_iff.mpr
    (Filter.mem_map.mpr (mem_of_superset univ_mem (fun i _ ↦ h i))))

def ul (g : ℕ → ℝ) := limUnder U g

theorem ul_spec {g : ℕ → ℝ} {a b : ℝ} (h : ∀ i, g i ∈ Icc a b) :
    ul g ∈ Icc a b ∧ Tendsto g U (𝓝 (ul g)) := by
  obtain ⟨t, ht, hlim⟩ := finite_limit h
  unfold ul
  rw [hlim.limUnder_eq]
  exact ⟨ht,hlim⟩

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

def en (x y : Seq p) : ℝ := ‖x - y‖ ^ p.toReal

theorem en_nn (x y : Seq p) : 0 ≤ en x y := by unfold en; positivity

theorem en_comm (x y : Seq p) : en x y = en y x := by
  unfold en
  rw [norm_sub_rev]

omit [Fact (1 ≤ p)] in
theorem en_sum (hp : 0 < p.toReal) (x y : Seq p) :
    HasSum (fun i ↦ |x i - y i| ^ p.toReal) (en x y) :=
  lp.hasSum_norm hp (x-y)

abbrev ptlim (f : ℕ → Seq p) (j : ℕ) := ul (fun i ↦ f i j)

theorem coord_limit {f : ℕ → Seq p} {C : ℝ} (h : ∀ i, ‖f i‖ ≤ C) :
    Tendsto (fun i ↦ (f i : ℕ → ℝ)) U (𝓝 (ptlim f)) := by
  apply tendsto_pi_nhds.mpr
  intro j
  apply (ul_spec (a := -C) (b := C) (g := fun i ↦ f i j) ?_).2
  intro i
  exact abs_le.mp ((lp.norm_apply_le_norm (one_pos.trans_le (Fact.out : 1 ≤ p)).ne' (f i) j).trans
    (h i))

def center (f : ℕ → Seq p) : Seq p := by
  classical
  exact if h : Memℓp (ptlim f) p then ⟨ptlim f,h⟩ else 0

theorem center_spec {f : ℕ → Seq p} {C : ℝ} (h : ∀ i, ‖f i‖ ≤ C) :
    ‖center f‖ ≤ C ∧ ∀ j, Tendsto (fun i ↦ f i j) U (𝓝 (center f j)) := by
  have t := coord_limit h
  have m : Memℓp (ptlim f) p := lp.memℓp_of_tendsto
    (isBounded_iff_forall_norm_le.mpr ⟨C,forall_mem_range.mpr h⟩) t
  rw [center,dif_pos m]
  exact ⟨lp.norm_le_of_tendsto (Eventually.of_forall h) t,tendsto_pi_nhds.mp t⟩

end LpO
