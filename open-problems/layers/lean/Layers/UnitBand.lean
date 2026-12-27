import Kalton.Graph

/-!
Every symmetric array of off-diagonal distances between one and two
can be represented exactly in an equivalent Hilbert norm.
-/
noncomputable section
open Set Topology Filter Metric TopologicalSpace
open scoped ENNReal
namespace Layers.UnitBand

structure Scores (I : Type*) where
  d : I → I → ℝ
  symm : ∀ i j, d i j = d j i
  lo : ∀ i j, 1 ≤ d i j
  hi : ∀ i j, d i j ≤ 2

abbrev H (I : Type*) := ↥(lp (fun _ : I ↦ ℝ) 2)
abbrev W (I : Type*) := ↥(lp (fun _ : I × I ↦ ℝ) ∞)

variable {I : Type*} (D : Scores I)

def score (x : H I) (p : I × I) : ℝ := D.d p.1 p.2 * (x p.1 - x p.2)

theorem score_bound (x : H I) (p : I × I) : ‖score D x p‖ ≤ 4 * ‖x‖ := by
  have he (k : I) := lp.norm_apply_le_norm (by simp) x k
  have hd : ‖D.d p.1 p.2‖ ≤ 2 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [D.lo p.1 p.2])]
    exact D.hi _ _
  rw [score,norm_mul]
  calc
    _ ≤ 2 * (2 * ‖x‖) := mul_le_mul hd
      ((norm_sub_le _ _).trans (by linarith [he p.1,he p.2])) (norm_nonneg _) (by norm_num)
    _ = _ := by ring

def T₀ : H I →ₗ[ℝ] W I where
  toFun x := ⟨score D x, memℓp_infty ⟨4 * ‖x‖, by
    rintro _ ⟨p, rfl⟩
    exact score_bound D x p⟩⟩
  map_add' x y := by
    apply lp.ext
    funext p
    change score D (x + y) p = score D x p + score D y p
    simp only [score, lp.coeFn_add, Pi.add_apply]
    ring
  map_smul' c x := by
    apply lp.ext
    funext p
    change score D (c • x) p = c * score D x p
    simp only [score, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    ring

def T : H I →L[ℝ] W I := (T₀ D).mkContinuous 4 (fun x ↦
  lp.norm_le_of_forall_le (by positivity) (score_bound D x))

def graph : H I →L[ℝ] H I × W I := (ContinuousLinearMap.id ℝ (H I)).prod (T D)
abbrev Space := ↥(graph D).range
def embed : H I →L[ℝ] Space D := (graph D).rangeRestrict
def back : Space D →L[ℝ] H I :=
  (ContinuousLinearMap.fst ℝ (H I) (W I)).comp ((graph D).range.subtypeL)

theorem inverse (z : Space D) : embed D (back D z) = z := by
  obtain ⟨⟨a,b⟩, h⟩ := z
  obtain ⟨x, hx⟩ := h
  apply Subtype.ext
  change graph D a = (a,b)
  have eq : x = a := congrArg Prod.fst hx
  exact (congrArg (graph D) eq.symm).trans hx

theorem complete : CompleteSpace (Space D) := by
  have he : ((graph D).range : Set (H I × W I)) = {p | T D p.1 = p.2} := by
    ext p
    constructor
    · rintro ⟨x, rfl⟩
      rfl
    · rintro h
      exact ⟨p.1, Prod.ext rfl h⟩
  have hc : IsClosed ((graph D).range : Set (H I × W I)) := by
    rw [he]
    exact isClosed_eq ((T D).continuous.comp continuous_fst) continuous_snd
  exact hc.completeSpace_coe

theorem refl : Kalton.ReflexiveSpace (Space D) :=
  Kalton.retract_reflexive (Kalton.hilbert_reflexive (H I)) (embed D) (back D) (inverse D)

theorem graph_norm (x : H I) : ‖embed D x‖ = max ‖x‖ ‖T D x‖ := rfl

variable [DecidableEq I]

def e (i : I) : H I := lp.single 2 i (1/2)

def copy (i : I) : Space D := embed D (e i)

theorem unit_norm (i : I) : ‖e i‖ = 1/2 := by
  unfold e
  rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), Real.norm_eq_abs]
  norm_num

theorem unit_dist_bound (i j : I) : ‖e i - e j‖ ≤ 1 := by
  linarith [norm_sub_le (e i) (e j),unit_norm i,unit_norm j]

theorem coord (i j a b : I) :
    (T D (e i - e j)) (a,b) =
     D.d a b * (((if a = i then 1/2 else 0) - (if a = j then 1/2 else 0)) -
       ((if b = i then 1/2 else 0) - (if b = j then 1/2 else 0))) := by
  change score D (e i - e j) (a,b) = _
  simp only [score, e, lp.coeFn_sub, Pi.sub_apply, lp.single_apply, Pi.single_apply]

theorem upper_coord {i j : I} (h : i ≠ j) (p : I × I) :
    ‖(T D (e i - e j)) p‖ ≤ D.d i j := by
  rcases p with ⟨a,b⟩
  rw [coord, Real.norm_eq_abs]
  have hi := D.lo i j
  by_cases hab : a = i ∧ b = j
  · rcases hab with ⟨rfl,rfl⟩
    norm_num [h, Ne.symm h, abs_of_nonneg (show 0 ≤ D.d a b by linarith)]
  by_cases hba : a = j ∧ b = i
  · rcases hba with ⟨rfl,rfl⟩
    norm_num [h, Ne.symm h, D.symm a b, abs_of_nonneg (show 0 ≤ D.d b a by linarith)]
  have he : |D.d a b| ≤ 2 := abs_le.mpr ⟨by linarith [D.lo a b],D.hi a b⟩
  rw [abs_mul]
  refine le_trans (mul_le_mul he (show _ ≤ (1/2:ℝ) from ?_) (abs_nonneg _) (by norm_num))
      (by linarith)
  split_ifs <;> first | norm_num; done | grind

theorem lower_coord {i j : I} (h : i ≠ j) :
    D.d i j ≤ ‖T D (e i - e j)‖ := by
  have he := lp.norm_apply_le_norm (show (∞ : ℝ≥0∞) ≠ 0 by simp) (T D (e i - e j)) (i,j)
  rw [coord, Real.norm_eq_abs] at he
  have hp : 0 ≤ D.d i j := by linarith [D.lo i j]
  norm_num [h, Ne.symm h, abs_of_nonneg hp] at he
  rw [map_sub]
  exact he

theorem realize {i j : I} (h : i ≠ j) : dist (copy D i) (copy D j) = D.d i j := by
  letI : Nonempty I := ⟨i⟩
  rw [dist_eq_norm,copy,copy,← map_sub,graph_norm]
  exact le_antisymm (max_le ((unit_dist_bound i j).trans (D.lo i j))
    (lp.norm_le_of_forall_le' _ (upper_coord D h))) ((lower_coord D h).trans (le_max_right _ _))

end Layers.UnitBand
