import Bidual.Space
import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.Topology.Instances.Nat

/-!
# Real c₀ and its decreasing sequence of tail radii
-/
noncomputable section
open Filter Topology
namespace Bidual

abbrev X := ZeroAtInftyContinuousMap ℕ ℝ

lemma site_le (x : X) (i : ℕ) : |x i| ≤ ‖x‖ := by
  rw [← Real.norm_eq_abs]
  exact BoundedContinuousFunction.norm_coe_le_norm x.toBCF _

lemma site_dist (x y : X) (i : ℕ) : |x i - y i| ≤ dist x y := by
  rw [← Real.dist_eq]
  exact BoundedContinuousFunction.dist_coe_le_dist (f := x.toBCF) (g := y.toBCF) _

lemma dist_le {x y : X} {r : ℝ} (hr : 0 ≤ r) (h : ∀ i, |x i - y i| ≤ r) :
    dist x y ≤ r := by
  refine (BoundedContinuousFunction.dist_le (f := x.toBCF) (g := y.toBCF) hr).mpr ?_
  intro i
  rw [Real.dist_eq]
  exact h i

lemma vanishes (x : X) {ε : ℝ} (hε : 0 < ε) : ∃ n : ℕ, ∀ i ≥ n, |x i| < ε := by
  have ht := zero_at_infty x
  rw [cocompact_eq_cofinite,Nat.cofinite_eq_atTop] at ht
  simpa only [Real.dist_eq,sub_zero] using eventually_atTop.mp (Metric.tendsto_nhds.mp ht _ hε)

def tau (x : X) (n : ℕ) := sSup {t : ℝ | ∃ i ≥ n, |x i| = t}

lemma tau_le {x : X} {n : ℕ} {r : ℝ} (h : ∀ i ≥ n, |x i| ≤ r) : tau x n ≤ r := by
  refine csSup_le ⟨_,n,le_rfl,rfl⟩ ?_
  rintro _ ⟨i,hi,rfl⟩
  exact h _ hi

lemma le_tau (x : X) {n i : ℕ} (h : n ≤ i) : |x i| ≤ tau x n := by
  refine le_csSup ⟨‖x‖,?_⟩ ⟨i,h,rfl⟩
  rintro _ ⟨j,_,rfl⟩
  exact site_le _ _

lemma tau_nonneg (x : X) (n : ℕ) : 0 ≤ tau x n :=
  (abs_nonneg _).trans (le_tau x (le_refl n))

lemma tau_antitone (x : X) : Antitone (tau x) := by
  intro i j h
  exact tau_le fun _ h' => le_tau _ (h.trans h')

lemma tau_norm (x : X) (n : ℕ) : tau x n ≤ ‖x‖ := tau_le fun _ _ => site_le _ _

lemma tau_diff (x y : X) (n : ℕ) : |tau x n - tau y n| ≤ dist x y := by
  have aux (x y : X) : tau x n ≤ dist x y + tau y n := by
    apply tau_le
    intro i hi
    have hl := le_tau y hi
    linarith [(abs_le.mp ((abs_abs_sub_abs_le_abs_sub (x i) (y i)).trans (site_dist x y i))).2]
  have hh := aux y x
  rw [dist_comm y] at hh
  exact abs_le.mpr ⟨by linarith,by linarith [aux x y]⟩

lemma cross (x : X) {i : ℕ} {u : ℝ} (hu : 0 < u) (hi : u < |x i|) :
    ∃ k, i ≤ k ∧ u < tau x k ∧ tau x (k+1) ≤ u := by
  classical
  have hc : ∃ n, tau x n ≤ u := by
    obtain ⟨n,hn⟩ := vanishes x hu
    exact ⟨n,tau_le fun j hj => (hn j hj).le⟩
  let t := Nat.find hc
  have ht : tau x t ≤ u := Nat.find_spec hc
  have hti : i < t := lt_of_not_ge fun h => (not_le.mpr hi) ((le_tau x h).trans ht)
  refine ⟨t-1,by omega,lt_of_not_ge (Nat.find_min hc (show t-1 < t by omega)),?_⟩
  rwa [show t-1+1 = t by omega]

lemma abs_min_le {a b c d t : ℝ} (h : |a-b| ≤ t) (h' : |c-d| ≤ t) :
    |min a c - min b d| ≤ t := by
  obtain ⟨h1,h2⟩ := abs_le.mp h
  obtain ⟨h3,h4⟩ := abs_le.mp h'
  rw [abs_le]
  rw [min_def,min_def]
  split_ifs <;> constructor <;> linarith

lemma abs_max_le {a b c d t : ℝ} (h : |a-b| ≤ t) (h' : |c-d| ≤ t) :
    |max a c - max b d| ≤ t := by
  obtain ⟨h1,h2⟩ := abs_le.mp h
  obtain ⟨h3,h4⟩ := abs_le.mp h'
  rw [abs_le]
  rw [max_def,max_def]
  split_ifs <;> constructor <;> linarith

end Bidual

