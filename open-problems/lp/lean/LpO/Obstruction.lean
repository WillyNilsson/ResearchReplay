import LpO.Test
import LpO.Scales

/-!
# An obstruction on every sphere
The formal estimate has constant two. This already rules out
coarse embeddings and gives collapse on every sphere for
uniformly continuous maps.
-/
noncomputable section
open scoped ENNReal
namespace LpO

variable {p : ℝ} {q : ℝ≥0∞} [Fact (1 ≤ q)]
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem sphere (hq : 2 ≤ q.toReal) (h : 4 - 4/q.toReal < p)
    (hs : ∀ k : ℕ, 0 < k → Nonempty (Strip X p k))
    (f : X → Seq q) {s C : ℝ} (hs₀ : 0 < s)
    (hc : ∀ x y, dist x y ≤ s → dist (f x) (f y) ≤ C)
    {t ε : ℝ} (ht : 0 < t) (hε : 0 < ε) :
    ∃ x y, dist x y = t ∧ dist (f x) (f y) ≤ 2*C+ε := by
  by_contra! hbad
  obtain ⟨B,hB⟩ := exists_nat_gt (6*t/s)
  have hB' : 0 < B := by exact_mod_cast (show 0 < (B:ℝ) from lt_trans (by positivity) hB)
  obtain ⟨k,n,m,d,hk,hn,hm,hd,hq',hk',hcontr⟩ := choose_scales hq h (ε⁻¹*C) B hB'
  obtain ⟨S⟩ := hs k hk
  let R := Strip.reach m n
  have hr : 6*t/s < R := hB.trans_le (hq'.symm.le.trans (Strip.reach_lower hm n))
  have hr₀ : 0 < R := lt_trans (by positivity) hr
  let a := t/R
  have ha : 0 < a := by unfold a; positivity
  let g (x : X) := ε⁻¹ • f (a • x)
  have hg (x y : X) : dist (g x) (g y) = ε⁻¹ * dist (f (a • x)) (f (a • y)) := by
    unfold g
    rw [dist_smul₀,Real.norm_eq_abs,abs_of_pos (by positivity)]
  have he (x y : X) : dist (a • x) (a • y) = a * dist x y := by
    rw [dist_smul₀,Real.norm_eq_abs,abs_of_pos ha]
  have hnear (x y : X) (hxy : dist x y ≤ 6) : dist (g x) (g y) ≤ ε⁻¹*C := by
    rw [hg]
    apply mul_le_mul_of_nonneg_left (hc _ _ ?_) (by positivity)
    rw [he]
    apply (mul_le_mul_of_nonneg_left hxy ha.le).trans
    unfold a
    rw [div_mul_eq_mul_div,div_le_iff₀ hr₀]
    linarith [(div_lt_iff₀ hs₀).mp hr]
  have hfar (x y : X) (hxy : dist x y = R) : 2*(ε⁻¹*C)+1 < dist (g x) (g y) := by
    have hh := hbad (a • x) (a • y) (by rw [he,hxy]; exact div_mul_cancel₀ _ hr₀.ne')
    rw [hg]
    have := mul_lt_mul_of_pos_left hh (by positivity : 0 < ε⁻¹)
    rw [mul_add,inv_mul_cancel₀ hε.ne'] at this
    linarith
  obtain ⟨G,hG⟩ := sample S (source_gt_two hq h) hq hn hm hk' hnear hfar
  exact hcontr.not_ge (hG.estimate hq (by positivity) hd)

theorem obstruction (hq : 2 ≤ q.toReal) (h : 4 - 4/q.toReal < p)
    (hs : ∀ k : ℕ, 0 < k → Nonempty (Strip X p k))
    (f : X → Seq q) : ¬ Coarse f := by
  intro hf
  obtain ⟨C,hC⟩ := hf.1 1
  obtain ⟨a,ha⟩ := hf.2 (2*C+2)
  obtain ⟨x,y,hxy,he⟩ := sphere hq h hs f zero_lt_one hC
    (lt_of_lt_of_le zero_lt_one (le_max_left 1 a)) zero_lt_one
  linarith [ha x y ((le_max_right _ _).trans hxy.symm.le)]

end LpO
