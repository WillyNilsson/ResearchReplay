import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# MQSphereBall

The last Hilbert-sphere step of the metric embedding.
For a real inner product space `E` and `x` in the closed unit ball, set
`F(x) = (x/2, sqrt(1 - ‖x‖²/4)) ∈ E × ℝ`.
On `E × ℝ` we use the sum-of-squares (Hilbert direct sum) quantities
`sqNorm p = ‖p.1‖² + p.2²` and `sqDist p q = ‖p.1 - q.1‖² + (p.2 - q.2)²`
rather than Mathlib's sup norm on products.

We prove `sqNorm (F x) = 1` and
`‖x - y‖²/4 ≤ sqDist (F x) (F y) ≤ ‖x - y‖²/3`,
which is stronger than the draft constants `1/4` and `1`
(distances between one half and one times `‖x - y‖`).
-/

namespace MQSphereBall

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The sphere map `x ↦ (x/2, sqrt(1 - ‖x‖²/4))`. -/
noncomputable def sphereMap (x : E) : E × ℝ :=
  (((1 : ℝ) / 2) • x, Real.sqrt (1 - ‖x‖ ^ 2 / 4))

/-- Sum-of-squares squared norm on `E × ℝ`. -/
noncomputable def sqNorm (p : E × ℝ) : ℝ := ‖p.1‖ ^ 2 + p.2 ^ 2

/-- Sum-of-squares squared distance on `E × ℝ`. -/
noncomputable def sqDist (p q : E × ℝ) : ℝ := ‖p.1 - q.1‖ ^ 2 + (p.2 - q.2) ^ 2

/-- Elementary real estimate for the last coordinate. -/
lemma aux (nx ny d u v : ℝ) (hnx0 : 0 ≤ nx) (hnx1 : nx ≤ 1)
    (hny0 : 0 ≤ ny) (hny1 : ny ≤ 1) (h1 : nx - ny ≤ d) (h2 : ny - nx ≤ d)
    (hu0 : 0 ≤ u) (hv0 : 0 ≤ v)
    (hu : u ^ 2 = 1 - nx ^ 2 / 4) (hv : v ^ 2 = 1 - ny ^ 2 / 4) :
    (u - v) ^ 2 ≤ d ^ 2 / 12 := by
  have hdiff : (nx - ny) ^ 2 ≤ d ^ 2 := by
    have hA : 0 ≤ d - (nx - ny) := by linarith
    have hB : 0 ≤ d + (nx - ny) := by linarith
    have := mul_nonneg hA hB
    nlinarith
  have hs : (nx + ny) ^ 2 ≤ 4 := by nlinarith
  have hu2 : 3 / 4 ≤ u ^ 2 := by rw [hu]; nlinarith
  have hv2 : 3 / 4 ≤ v ^ 2 := by rw [hv]; nlinarith
  have hprod : 9 / 16 ≤ (u * v) ^ 2 := by
    rw [mul_pow]
    have := mul_le_mul hu2 hv2 (by norm_num) (by nlinarith)
    linarith
  have huv : 3 / 4 ≤ u * v := by
    by_contra h
    have h' : u * v < 3 / 4 := not_le.mp h
    nlinarith [mul_nonneg hu0 hv0, h']
  have hsum : 3 ≤ (u + v) ^ 2 := by nlinarith
  have key : (u - v) ^ 2 * (u + v) ^ 2 = (nx - ny) ^ 2 * (nx + ny) ^ 2 / 16 := by
    have e : (u - v) * (u + v) = u ^ 2 - v ^ 2 := by ring
    rw [← mul_pow, e, hu, hv]
    ring
  have hab : (nx - ny) ^ 2 * (nx + ny) ^ 2 ≤ d ^ 2 * 4 :=
    mul_le_mul hdiff hs (sq_nonneg _) (sq_nonneg _)
  have h3 : (u - v) ^ 2 * 3 ≤ (u - v) ^ 2 * (u + v) ^ 2 :=
    mul_le_mul_of_nonneg_left hsum (sq_nonneg (u - v))
  nlinarith

lemma sqDist_sphereMap (x y : E) :
    sqDist (sphereMap x) (sphereMap y)
      = ‖x - y‖ ^ 2 / 4
        + (Real.sqrt (1 - ‖x‖ ^ 2 / 4) - Real.sqrt (1 - ‖y‖ ^ 2 / 4)) ^ 2 := by
  simp only [sqDist, sphereMap]
  rw [← smul_sub, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  ring

/-- Scope: the image of the closed unit ball lies on the unit sphere of `E × ℝ`
(sum-of-squares norm). -/
theorem sqNorm_sphereMap (x : E) (hx : ‖x‖ ≤ 1) : sqNorm (sphereMap x) = 1 := by
  simp only [sqNorm, sphereMap]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have h0 : 0 ≤ 1 - ‖x‖ ^ 2 / 4 := by nlinarith [norm_nonneg x]
  rw [Real.sq_sqrt h0]
  ring

/-- Scope: two-sided squared distance comparison on the closed unit ball,
with constants `1/4` and `1/3` (stronger than the draft's `1/4` and `1`). -/
theorem sqDist_sphereMap_bounds (x y : E) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖x - y‖ ^ 2 / 4 ≤ sqDist (sphereMap x) (sphereMap y) ∧
      sqDist (sphereMap x) (sphereMap y) ≤ ‖x - y‖ ^ 2 / 3 := by
  rw [sqDist_sphereMap]
  have hlow : ‖x - y‖ ^ 2 / 4 ≤ ‖x - y‖ ^ 2 / 4
      + (Real.sqrt (1 - ‖x‖ ^ 2 / 4) - Real.sqrt (1 - ‖y‖ ^ 2 / 4)) ^ 2 := by
    have hsq := sq_nonneg
      (Real.sqrt (1 - ‖x‖ ^ 2 / 4) - Real.sqrt (1 - ‖y‖ ^ 2 / 4))
    linarith
  refine ⟨hlow, ?_⟩
  have hab := abs_le.mp (abs_norm_sub_norm_le x y)
  have h0x : 0 ≤ 1 - ‖x‖ ^ 2 / 4 := by nlinarith [norm_nonneg x]
  have h0y : 0 ≤ 1 - ‖y‖ ^ 2 / 4 := by nlinarith [norm_nonneg y]
  have := aux ‖x‖ ‖y‖ ‖x - y‖ (Real.sqrt (1 - ‖x‖ ^ 2 / 4))
    (Real.sqrt (1 - ‖y‖ ^ 2 / 4)) (norm_nonneg x) hx (norm_nonneg y) hy
    hab.2 (by linarith [hab.1]) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (Real.sq_sqrt h0x) (Real.sq_sqrt h0y)
  linarith

/-- Scope: the draft's constants: squared distances between `1/4` and `1` times
`‖x - y‖²` (i.e. distances between one half and one times). -/
theorem sqDist_sphereMap_draft (x y : E) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    (1 / 4) * ‖x - y‖ ^ 2 ≤ sqDist (sphereMap x) (sphereMap y) ∧
      sqDist (sphereMap x) (sphereMap y) ≤ ‖x - y‖ ^ 2 := by
  obtain ⟨h1, h2⟩ := sqDist_sphereMap_bounds x y hx hy
  constructor
  · linarith
  · nlinarith [sq_nonneg ‖x - y‖]

end MQSphereBall

#print axioms MQSphereBall.sqNorm_sphereMap
#print axioms MQSphereBall.sqDist_sphereMap_bounds
#print axioms MQSphereBall.sqDist_sphereMap_draft
