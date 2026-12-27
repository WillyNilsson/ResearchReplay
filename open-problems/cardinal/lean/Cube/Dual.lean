import Cube.Imports

/-! The finite transportation-cost norm in dual form. -/

namespace Cube

open Finset

noncomputable section

variable {ι M : Type*} [Fintype ι] [Fintype M] [MetricSpace M]

/-- A potential of Lipschitz constant at most one. -/
def UnitLip (f : M → ℝ) : Prop := ∀ x y, f x - f y ≤ dist x y

/-- Pair a linear combination of the columns of the atomic weight matrix with a potential. -/
def value (a : M → ι → ℝ) (u : ι → ℝ) (f : M → ℝ) : ℝ :=
  ∑ z, (a z ⬝ᵥ u) * f z

/-- Signed atomic measures representing a linear isometry from real sup space.
The sum condition is zero mass of each column. The least upper bound is the
Kantorovich--Rubinstein norm. -/
def Isometric (a : M → ι → ℝ) : Prop :=
  (∑ z, a z) = 0 ∧ ∀ u, IsLUB ((value a u) '' {f | UnitLip f}) ‖u‖

variable {a : M → ι → ℝ} {f : M → ℝ}

theorem Isometric.le (ha : Isometric a) (hf : UnitLip f) (u : ι → ℝ) :
    value a u f ≤ ‖u‖ :=
  (ha.2 u).1 (Set.mem_image_of_mem _ hf)

theorem Isometric.attains [Nonempty M] (ha : Isometric a) (u : ι → ℝ) :
    ∃ f : M → ℝ, UnitLip f ∧ value a u f = ‖u‖ := by
  obtain ⟨o⟩ := ‹Nonempty M›
  let box : Set (M → ℝ) := {f | ∀ z, f z ∈ Set.Icc (-dist z o) (dist z o)}
  have hb : IsCompact box := isCompact_pi_infinite fun z => isCompact_Icc
  have hc : IsClosed {g : M → ℝ | UnitLip g} := by
    unfold UnitLip
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun z => isClosed_iInter fun w =>
      isClosed_le ((continuous_apply z).sub (continuous_apply w)) continuous_const
  have hv : Continuous (value a u) :=
    continuous_finset_sum _ fun z _ => continuous_const.mul (continuous_apply z)
  have hn : (box ∩ {g : M → ℝ | UnitLip g}).Nonempty := by
    refine ⟨fun _ => 0, fun z => ⟨neg_nonpos.mpr dist_nonneg, dist_nonneg⟩, ?_⟩
    intro x y
    simp
  obtain ⟨f, hf, hfm⟩ := (hb.inter_right hc).exists_isMaxOn hn hv.continuousOn
  refine ⟨f, hf.2, le_antisymm (ha.le hf.2 u) ((ha.2 u).2 ?_)⟩
  rintro _ ⟨g, hg, rfl⟩
  let g' : M → ℝ := fun z => g z - g o
  have hg' : g' ∈ box ∩ {g : M → ℝ | UnitLip g} := by
    constructor
    · intro z
      refine ⟨?_, hg z o⟩
      change -dist z o ≤ g z - g o
      rw [dist_comm]
      linarith [hg o z]
    · intro x y
      dsimp [g']
      linarith [hg x y]
  have hgg : value a u g' = value a u g := by
    simp only [value, g', mul_sub, sum_sub_distrib, ← sum_mul,
      ← sum_dotProduct, ha.1, zero_dotProduct, zero_mul, sub_zero]
  rw [← hgg]
  exact hfm hg'

omit [MetricSpace M] in
theorem value_add (a : M → ι → ℝ) (u v : ι → ℝ) (f : M → ℝ) :
    value a (u + v) f = value a u f + value a v f := by
  simp only [value, dotProduct_add, add_mul, sum_add_distrib]

omit [MetricSpace M] in
theorem value_smul (a : M → ι → ℝ) (c : ℝ) (u : ι → ℝ) (f : M → ℝ) :
    value a (c • u) f = c * value a u f := by
  simp only [value, dotProduct_smul, smul_eq_mul, mul_assoc, mul_sum]

omit [MetricSpace M] in
theorem value_neg (a : M → ι → ℝ) (u : ι → ℝ) (f : M → ℝ) :
    value a (-u) f = -value a u f := by
  simp only [value, dotProduct_neg, neg_mul, sum_neg_distrib]

/-- Norm attainment on the axes produces all coordinate potentials at once. -/
theorem Isometric.coordinates [Nonempty M] (ha : Isometric a) :
    ∃ F : ι → M → ℝ, (∀ i, UnitLip (F i)) ∧ ∀ i u, value a u (F i) = u i := by
  classical
  have aux (i : ι) : ∃ g : M → ℝ, UnitLip g ∧ ∀ u, value a u g = u i := by
    let e : ι → ℝ := Pi.single i 1
    obtain ⟨g, hg, hge⟩ := ha.attains e
    have h1 : value a e g = 1 := hge.trans (by simp [e, Pi.norm_single])
    have hup (u : ι → ℝ) : value a u g ≤ u i := by
      let v := u + (‖u‖ - u i) • e
      have hv : ‖v‖ ≤ ‖u‖ := by
        refine (pi_norm_le_iff_of_nonneg (norm_nonneg u)).2 fun j => ?_
        by_cases h : j = i
        · subst j
          simp [v, e]
        · simpa [v, e, h] using norm_le_pi_norm u j
      have h := (ha.le hg v).trans hv
      rw [show v = u + (‖u‖ - u i) • e from rfl, value_add, value_smul, h1] at h
      linarith
    refine ⟨g, hg, fun u => le_antisymm (hup u) ?_⟩
    have h := hup (-u)
    rw [value_neg, Pi.neg_apply] at h
    linarith
  choose F hu hF using aux
  exact ⟨F, hu, hF⟩

end
end Cube
