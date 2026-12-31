import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# SexticCMLine

The elementary biquadratic decomposition behind the CM switch (Section 6a).

Setting: `L` is a field and a `K`-algebra (a field extension `L/K`). There are two
`K`-algebra endomorphisms `c, s` of `L` that are involutions and commute. We assume
characteristic different from two in the form `(2 : K) ≠ 0`.

"The common invariant field equals `K`" is the equation `hfix`: every element fixed by
both `c` and `s` lies in the image of `K`.

The four projectors are `(1 + e c)(1 + d s)/4` with signs `e, d ∈ {1, -1}`.
-/

namespace SexticCMLine

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- The underlying function of the projector `(1 + e c)(1 + d s)/4`. -/
def projFun (c s : L →ₐ[K] L) (e d : K) (v : L) : L :=
  (4 : K)⁻¹ • (v + e • c v + d • s v + (e * d) • c (s v))

/-- The `K`-linear projector `(1 + e c)(1 + d s)/4`. -/
def proj (c s : L →ₐ[K] L) (e d : K) : L →ₗ[K] L where
  toFun := projFun c s e d
  map_add' v w := by
    simp only [projFun, map_add, smul_add]
    abel
  map_smul' a v := by
    simp only [projFun, Algebra.smul_def, map_mul, map_add, AlgHom.commutes,
      RingHom.id_apply]
    ring

theorem proj_apply (c s : L →ₐ[K] L) (e d : K) (v : L) :
    proj c s e d v = projFun c s e d v := rfl

/-- The four projectors sum to the identity. -/
theorem proj_sum (c s : L →ₐ[K] L) (h2 : (2 : K) ≠ 0) (v : L) :
    proj c s 1 1 v + proj c s 1 (-1) v + proj c s (-1) 1 v + proj c s (-1) (-1) v = v := by
  have h4 : (4 : K) ≠ 0 := by
    have h : (4 : K) = 2 * 2 := by norm_num
    rw [h]
    exact mul_ne_zero h2 h2
  have hq : algebraMap K L (4 : K)⁻¹ * 4 = 1 := by
    have h : algebraMap K L (4 : K) = 4 := map_ofNat _ 4
    rw [← h, ← map_mul, inv_mul_cancel₀ h4, map_one]
  simp only [proj_apply, projFun, Algebra.smul_def, map_mul, map_neg, map_one]
  linear_combination v * hq

/-- The image of the projector lies in the `e`-eigenspace of `c`. -/
theorem proj_c_eigen (c s : L →ₐ[K] L) (hc : ∀ v, c (c v) = v) (e d : K)
    (he : e * e = 1) (v : L) :
    c (proj c s e d v) = e • proj c s e d v := by
  have he' : algebraMap K L e * algebraMap K L e = 1 := by
    rw [← map_mul, he, map_one]
  simp only [proj_apply, projFun, Algebra.smul_def, map_mul, map_add, AlgHom.commutes, hc]
  linear_combination
    (-(algebraMap K L (4 : K)⁻¹) * (c v + algebraMap K L d * c (s v))) * he'

/-- The image of the projector lies in the `d`-eigenspace of `s`. -/
theorem proj_s_eigen (c s : L →ₐ[K] L) (hs : ∀ v, s (s v) = v)
    (hcs : ∀ v, c (s v) = s (c v)) (e d : K) (hd : d * d = 1) (v : L) :
    s (proj c s e d v) = d • proj c s e d v := by
  have hd' : algebraMap K L d * algebraMap K L d = 1 := by
    rw [← map_mul, hd, map_one]
  have hsc : ∀ w, s (c w) = c (s w) := fun w => (hcs w).symm
  simp only [proj_apply, projFun, Algebra.smul_def, map_mul, map_add, AlgHom.commutes,
    hsc, hs]
  linear_combination
    (-(algebraMap K L (4 : K)⁻¹) * (s v + algebraMap K L e * c (s v))) * hd'

/-- The projector acts on a simultaneous eigenvector by an explicit scalar. -/
theorem proj_eigen (c s : L →ₐ[K] L) (e d e' d' : K) (v : L)
    (hcv : c v = e' • v) (hsv : s v = d' • v) :
    proj c s e d v = ((4 : K)⁻¹ * ((1 + e * e') * (1 + d * d'))) • v := by
  rw [Algebra.smul_def] at hcv hsv
  simp only [proj_apply, projFun, Algebra.smul_def, hsv, map_mul, AlgHom.commutes, hcv,
    map_add, map_one]
  ring

/-- The projector is the identity on its own simultaneous eigenspace. -/
theorem proj_id (c s : L →ₐ[K] L) (h2 : (2 : K) ≠ 0) (e d : K)
    (he : e * e = 1) (hd : d * d = 1) (v : L)
    (hcv : c v = e • v) (hsv : s v = d • v) :
    proj c s e d v = v := by
  have h4 : (4 : K) ≠ 0 := by
    have h : (4 : K) = 2 * 2 := by norm_num
    rw [h]
    exact mul_ne_zero h2 h2
  rw [proj_eigen c s e d e d v hcv hsv, he, hd]
  have h : (4 : K)⁻¹ * ((1 + 1) * (1 + 1)) = 1 := by
    rw [show ((1 : K) + 1) * (1 + 1) = 4 by norm_num]
    exact inv_mul_cancel₀ h4
  rw [h, one_smul]

/-- The projector annihilates the other character spaces. -/
theorem proj_annihilate (c s : L →ₐ[K] L) (e d e' d' : K)
    (he : e = 1 ∨ e = -1) (hd : d = 1 ∨ d = -1)
    (he' : e' = 1 ∨ e' = -1) (hd' : d' = 1 ∨ d' = -1)
    (hne : (e, d) ≠ (e', d')) (v : L)
    (hcv : c v = e' • v) (hsv : s v = d' • v) :
    proj c s e d v = 0 := by
  rw [proj_eigen c s e d e' d' v hcv hsv]
  have h : (1 + e * e') * (1 + d * d') = 0 := by
    rcases he with rfl | rfl <;> rcases he' with rfl | rfl <;>
      rcases hd with rfl | rfl <;> rcases hd' with rfl | rfl <;>
      (try norm_num at hne) <;> norm_num
  rw [h, mul_zero, zero_smul]

/-- Under `hfix`, a simultaneous eigenspace containing `w ≠ 0` is the `K`-line through `w`. -/
theorem line (c s : L →ₐ[K] L)
    (hfix : ∀ a : L, c a = a → s a = a → ∃ k : K, algebraMap K L k = a)
    (w z α β : L) (hw : w ≠ 0) (hα : α ≠ 0) (hβ : β ≠ 0)
    (hcw : c w = α * w) (hsw : s w = β * w)
    (hcz : c z = α * z) (hsz : s z = β * z) :
    ∃ k : K, z = algebraMap K L k * w := by
  obtain ⟨k, hk⟩ := hfix (z * w⁻¹)
    (by
      rw [map_mul, map_inv₀, hcz, hcw, mul_inv, mul_comm α z, mul_assoc,
        ← mul_assoc α α⁻¹, mul_inv_cancel₀ hα, one_mul])
    (by
      rw [map_mul, map_inv₀, hsz, hsw, mul_inv, mul_comm β z, mul_assoc,
        ← mul_assoc β β⁻¹, mul_inv_cancel₀ hβ, one_mul])
  refine ⟨k, ?_⟩
  rw [hk, mul_assoc, inv_mul_cancel₀ hw, mul_one]

/-- `x*y` spans the `(-,-)` space, and `x², y²` lie in `K`. -/
theorem prod_line (c s : L →ₐ[K] L)
    (hfix : ∀ a : L, c a = a → s a = a → ∃ k : K, algebraMap K L k = a)
    (x y : L) (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (hcx : c x = -x) (hsx : s x = x) (hcy : c y = y) (hsy : s y = -y) :
    c (x * y) = -(x * y) ∧ s (x * y) = -(x * y) ∧ x * y ≠ 0 ∧
      (∀ z : L, c z = -z → s z = -z → ∃ k : K, z = algebraMap K L k * (x * y)) ∧
      (∃ k : K, algebraMap K L k = x ^ 2) ∧ (∃ k : K, algebraMap K L k = y ^ 2) := by
  have hc1 : c (x * y) = -(x * y) := by rw [map_mul, hcx, hcy]; ring
  have hs1 : s (x * y) = -(x * y) := by rw [map_mul, hsx, hsy]; ring
  have hm1 : (-1 : L) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  refine ⟨hc1, hs1, mul_ne_zero hx0 hy0, ?_, ?_, ?_⟩
  · intro z hz1 hz2
    exact line c s hfix (x * y) z (-1) (-1) (mul_ne_zero hx0 hy0) hm1 hm1
      (by rw [hc1, neg_one_mul]) (by rw [hs1, neg_one_mul])
      (by rw [hz1, neg_one_mul]) (by rw [hz2, neg_one_mul])
  · exact hfix (x ^ 2) (by rw [map_pow, hcx, neg_sq]) (by rw [map_pow, hsx])
  · exact hfix (y ^ 2) (by rw [map_pow, hcy]) (by rw [map_pow, hsy, neg_sq])

/-- Scope: decomposition of every element of `L` over `K` along `1, x, y, x*y`,
obtained from the four projectors and the line property of each character space. -/
theorem decomp (c s : L →ₐ[K] L) (h2 : (2 : K) ≠ 0)
    (hc : ∀ v, c (c v) = v) (hs : ∀ v, s (s v) = v) (hcs : ∀ v, c (s v) = s (c v))
    (hfix : ∀ a : L, c a = a → s a = a → ∃ k : K, algebraMap K L k = a)
    (x y : L) (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (hcx : c x = -x) (hsx : s x = x) (hcy : c y = y) (hsy : s y = -y) (z : L) :
    ∃ a b b' d : K, z = algebraMap K L a + algebraMap K L b * x +
      algebraMap K L b' * y + algebraMap K L d * (x * y) := by
  have hsum := proj_sum c s h2 z
  have h11 : (1 : K) * 1 = 1 := by norm_num
  have hmm : (-1 : K) * (-1) = 1 := by norm_num
  have hm1 : (-1 : L) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  obtain ⟨a, ha⟩ := line c s hfix 1 (proj c s 1 1 z) 1 1 one_ne_zero one_ne_zero
    one_ne_zero (by rw [map_one, one_mul]) (by rw [map_one, one_mul])
    (by rw [proj_c_eigen c s hc 1 1 h11, one_smul, one_mul])
    (by rw [proj_s_eigen c s hs hcs 1 1 h11, one_smul, one_mul])
  obtain ⟨b, hb⟩ := line c s hfix x (proj c s (-1) 1 z) (-1) 1 hx0 hm1 one_ne_zero
    (by rw [hcx, neg_one_mul]) (by rw [hsx, one_mul])
    (by rw [proj_c_eigen c s hc (-1) 1 hmm, neg_one_smul, neg_one_mul])
    (by rw [proj_s_eigen c s hs hcs (-1) 1 h11, one_smul, one_mul])
  obtain ⟨b', hb'⟩ := line c s hfix y (proj c s 1 (-1) z) 1 (-1) hy0 one_ne_zero hm1
    (by rw [hcy, one_mul]) (by rw [hsy, neg_one_mul])
    (by rw [proj_c_eigen c s hc 1 (-1) h11, one_smul, one_mul])
    (by rw [proj_s_eigen c s hs hcs 1 (-1) hmm, neg_one_smul, neg_one_mul])
  obtain ⟨d, hd⟩ := line c s hfix (x * y) (proj c s (-1) (-1) z) (-1) (-1)
    (mul_ne_zero hx0 hy0) hm1 hm1
    (by rw [map_mul, hcx, hcy]; ring) (by rw [map_mul, hsx, hsy]; ring)
    (by rw [proj_c_eigen c s hc (-1) (-1) hmm, neg_one_smul, neg_one_mul])
    (by rw [proj_s_eigen c s hs hcs (-1) (-1) hmm, neg_one_smul, neg_one_mul])
  rw [ha, hb, hb', hd] at hsum
  exact ⟨a, b, b', d, by rw [← hsum]; ring⟩

end SexticCMLine

#print axioms SexticCMLine.proj_sum
#print axioms SexticCMLine.proj_c_eigen
#print axioms SexticCMLine.proj_s_eigen
#print axioms SexticCMLine.proj_id
#print axioms SexticCMLine.proj_annihilate
#print axioms SexticCMLine.prod_line
#print axioms SexticCMLine.decomp
