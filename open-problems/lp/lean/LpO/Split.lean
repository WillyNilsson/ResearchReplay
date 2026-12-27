import LpO.Basic

/-!
# Splitting the p-th power along a coordinatewise limit
Against a fixed translate only the finite part of the tail matters.
-/
noncomputable section
open Set Filter Topology
open scoped ENNReal
namespace LpO

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]
variable {f : ℕ → Seq p} {C : ℝ}

def radius (f : ℕ → Seq p) (x : Seq p) := ul (fun i ↦ dist (f i) x)

theorem radius_lim (hf : ∀ i, ‖f i‖ ≤ C) (x : Seq p) :
    Tendsto (fun i ↦ dist (f i) x) U (𝓝 (radius f x)) :=
  (ul_spec (a := 0) (b := C + ‖x‖) fun i ↦ ⟨dist_nonneg,
    (dist_le_norm_add_norm (f i) x).trans (add_le_add_left (hf i) _)⟩).2

theorem radius_cont (hf : ∀ i, ‖f i‖ ≤ C) : Continuous (radius f) := by
  suffices LipschitzWith 1 (radius f) from this.continuous
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simp only [NNReal.coe_one,one_mul]
  apply le_of_tendsto ((radius_lim hf x).dist (radius_lim hf y))
  exact Eventually.of_forall fun i ↦ by
    rw [Real.dist_eq]
    simpa only [dist_comm x (f i),dist_comm y (f i)] using abs_dist_sub_le x y (f i)

theorem energy_lim (hf : ∀ i, ‖f i‖ ≤ C) (x : Seq p) :
    Tendsto (fun i ↦ en (f i) x) U (𝓝 ((radius f x)^p.toReal)) := by
  simp only [en, ← dist_eq_norm]
  exact (radius_lim hf x).rpow_const (Or.inr ENNReal.toReal_nonneg)

theorem finite_split (hp : 0 < p.toReal) (hf : ∀ i, ‖f i‖ ≤ C)
    (x : Seq p) (s : Finset ℕ) (h : ∀ j ∉ s, x j = center f j) :
    (radius f x)^p.toReal - (radius f (center f))^p.toReal = en (center f) x := by
  let a := center f
  let H := fun (y : Seq p) (j : ℕ) ↦ |y j-x j|^p.toReal - |y j-a j|^p.toReal
  have he (y : Seq p) : en y x - en y a = ∑ j ∈ s, H y j := by
    apply ((en_sum hp y x).sub (en_sum hp y a)).unique
    apply hasSum_sum_of_ne_finset_zero
    intro j hj
    change H y j = 0
    simp [H, h j hj, a]
  have hid : (∑ j ∈ s, H a j) = en a x := by
    rw [← he, en, en,sub_self,norm_zero,Real.zero_rpow hp.ne',sub_zero]
  have hl := (energy_lim hf x).sub (energy_lim hf a)
  change Tendsto (fun i ↦ en (f i) x - en (f i) a) _ _ at hl
  simp only [he] at hl
  rw [← hid]
  apply tendsto_nhds_unique hl
  apply tendsto_finset_sum
  intro j _
  have t := (center_spec hf).2 j
  exact (((t.sub_const (x j)).abs).rpow_const (Or.inr hp.le)).sub
    (((t.sub_const (a j)).abs).rpow_const (Or.inr hp.le))

/-- The extra energy of an escaping sequence. -/
def loss (f : ℕ → Seq p) := (radius f (center f))^p.toReal

theorem split (hp : 0 < p.toReal) (hf : ∀ i, ‖f i‖ ≤ C)
    (x : Seq p) :
    Tendsto (fun i ↦ en (f i) x) U (𝓝 (en (center f) x + loss f)) := by
  have ht := (ENNReal.toReal_pos_iff.mp hp).2.ne
  let a := center f
  let g := fun s : Finset ℕ ↦ a + ∑ j ∈ s, (lp.single p j ((x-a) j) : Seq p)
  have hg : Tendsto g atTop (𝓝 x) := by
    simpa only [add_sub_cancel] using
      (show Tendsto g atTop (𝓝 (a+(x-a))) from
        tendsto_const_nhds.add (lp.hasSum_single ht (x-a)))
  have he (s : Finset ℕ) : (radius f (g s))^p.toReal - loss f = en a (g s) := by
    apply finite_split hp hf _ s
    intro j hj
    simp [g,lp.coeFn_single,Finset.sum_pi_single,hj,a]
  have hh : (radius f x)^p.toReal - loss f = en a x := by
    have hu := ((((radius_cont hf).tendsto x).comp hg).rpow_const
      (p := p.toReal) (Or.inr hp.le)).sub_const (loss f)
    have hv : Tendsto (fun s ↦ en a (g s)) atTop (𝓝 (en a x)) :=
      ((tendsto_const_nhds.sub hg).norm).rpow_const (Or.inr hp.le)
    exact tendsto_nhds_unique (hu.congr he) hv
  rw [← sub_eq_iff_eq_add.mp hh]
  exact energy_lim hf x

end LpO
