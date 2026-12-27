import LpO.Moments

/-!
# Disjoint rows of normal random variables
Choose a row uniformly, then sample independent standard normals.
-/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal
namespace LpO

def rows (k : ℕ) : Measure (Fin k) := (k:ℝ≥0∞)⁻¹ • Measure.count

variable {k : ℕ} [nk : NeZero k] {p : ℝ≥0∞}

instance : IsProbabilityMeasure (rows k) := by
  constructor
  have he : (Measure.count (α:=Fin k)) Set.univ = (k:ℝ≥0∞) := by
    rw [Measure.count_apply_finite _ (Set.finite_univ)]
    simp
  rw [rows,Measure.smul_apply,he,smul_eq_mul,ENNReal.inv_mul_cancel (by exact_mod_cast NeZero.ne k) (by simp)]

abbrev rowSpace (k : ℕ) := Fin k × Stream
abbrev rowLaw (k : ℕ) := (rows k).prod streams

def unitVec (i : Fin k) (n : ℕ) (z : rowSpace k) : ℝ :=
  if z.1 = i then z.2 n else 0

include nk in
theorem unit_mem (hp : p ≠ ∞) (i : Fin k) (n : ℕ) : MemLp (unitVec i n) p (rowLaw k) := by
  let S := (Prod.fst : rowSpace k → Fin k) ⁻¹' {i}
  have hS : MeasurableSet S := (measurableSet_singleton i).preimage measurable_fst
  have he : unitVec i n = S.indicator (fun z : rowSpace k ↦ z.2 n) := by
    ext z
    simp [unitVec,Set.indicator,S]
  rw [he]
  apply MemLp.indicator hS
  have hm : MeasurePreserving (fun z : rowSpace k ↦ z.2 n) (rowLaw k) normal :=
    (eval_law n).comp measurePreserving_snd
  exact (memLp_id_gaussianReal' p hp).comp_measurePreserving hm

def basisVec (hp : p ≠ ∞) (i : Fin k) (n : ℕ) : Lp ℝ p (rowLaw k) :=
  (unit_mem hp i n).toLp _

theorem basis_combo (hp : p ≠ ∞) (s : Finset ℕ) (u : Fin k → ℕ → ℕ)
    (c : Fin k → ℕ → ℝ) :
    ⇑(∑ i, ∑ j ∈ s, c i j • basisVec hp i (u i j)) =ᵐ[rowLaw k]
      (fun z ↦ ∑ j ∈ s, c z.1 j * z.2 (u z.1 j)) := by
  have he (i : Fin k) (j : ℕ) :
      ⇑(c i j • basisVec hp i (u i j)) =ᵐ[rowLaw k]
      (fun z ↦ c i j * unitVec i (u i j) z) := by
    refine (Lp.coeFn_smul _ _).trans ?_
    filter_upwards [(unit_mem hp i (u i j)).coeFn_toLp] with z hz
    exact congrArg (c i j * ·) hz
  refine (sum_coe Finset.univ _ _ (fun i ↦ sum_coe s _ _ (he i))).trans ?_
  filter_upwards with z
  rw [sum_eq_single_of_mem z.1 (mem_univ _)]
  · simp [unitVec]
  · intro i _ hi
    simp [unitVec,Ne.symm hi]

theorem basis_norm (hp : 0 < p.toReal) (ht : p ≠ ∞) (s : Finset ℕ) (u : Fin k → ℕ → ℕ)
    (hu : ∀ i, Set.InjOn (u i) (↑s)) (c : Fin k → ℕ → ℝ) :
    ‖∑ i, ∑ j ∈ s, c i j • basisVec ht i (u i j)‖^p.toReal =
      ((k:ℝ)⁻¹ * moment p.toReal) * ∑ i, (∑ j ∈ s, (c i j)^2)^(p.toReal/2) := by
  let Y : rowSpace k → ℝ := fun z ↦ ∑ j ∈ s, c z.1 j * z.2 (u z.1 j)
  let F := ∑ i, ∑ j ∈ s, c i j • basisVec ht i (u i j)
  have he : ⇑F =ᵐ[rowLaw k] Y := basis_combo ht s u c
  have hi : Integrable (fun z ↦ ‖Y z‖^p.toReal) (rowLaw k) := by
    refine ((Lp.memLp F).integrable_norm_rpow (ENNReal.toReal_pos_iff.mp hp).1.ne' ht).congr ?_
    filter_upwards [he] with z hz
    rw [hz]
  rw [norm_moment hp F Y he,integral_prod _ hi, rows, integral_smul_measure,integral_count,
    ENNReal.toReal_inv,ENNReal.toReal_natCast,smul_eq_mul]
  simp only [Y,integral_combo s _ (hu _) _ _ hp.le]
  rw [← sum_mul]
  ring

end LpO
