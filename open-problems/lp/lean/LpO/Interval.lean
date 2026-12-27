import LpO.Quantile
import LpO.Rows
import LpO.Strip

/-!
# Isometric strips inside the usual real Lp of the unit interval
-/
noncomputable section
open Set MeasureTheory Finset
open scoped ENNReal unitInterval
namespace LpO

abbrev IntervalLp (p : ℝ≥0∞) := Lp ℝ p (volume : Measure I)

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

theorem interval_strips (hp : 0 < p.toReal) (k : ℕ) (hk : 0 < k) :
    Nonempty (Strip (IntervalLp p) p.toReal k) := by
  letI : NeZero k := ⟨hk.ne'⟩
  have ht := (ENNReal.toReal_pos_iff.mp hp).2.ne
  obtain ⟨g,hg⟩ := sample_interval (rowLaw k)
  let T : Lp ℝ p (rowLaw k) →ₗᵢ[ℝ] IntervalLp p := Lp.compMeasurePreservingₗᵢ ℝ g hg
  let R := (k:ℝ)⁻¹ * moment p.toReal
  have hm := moment_pos hp
  have hR : 0 < R := by unfold R; positivity
  let a := R⁻¹ ^ p.toReal⁻¹
  have ha : 0 < a := by unfold a; positivity
  refine ⟨⟨fun i j ↦ T (a • basisVec ht i j),?_⟩⟩
  intro s u hu c
  simp only [← map_smul,← map_sum,T.norm_map]
  have hswap (i : Fin k) (j : ℕ) :
      c i j • a • basisVec ht i (u i j) = a • c i j • basisVec ht i (u i j) :=
    smul_comm _ _ _
  simp only [hswap,← Finset.smul_sum]
  rw [norm_smul, Real.norm_eq_abs,abs_of_pos ha,Real.mul_rpow ha.le (norm_nonneg _),
    basis_norm hp ht s u hu c,show a^p.toReal = R⁻¹ from
      Real.rpow_inv_rpow (by positivity) hp.ne',← mul_assoc,inv_mul_cancel₀ hR.ne',one_mul]

end LpO
