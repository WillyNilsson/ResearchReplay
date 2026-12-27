import Kalton.Graph

/-!
# An exact order matrix in the graph norm
-/
noncomputable section
open Set Topology Filter Metric TopologicalSpace
open scoped ENNReal
namespace Kalton.Sharp

def e (k : Idx) : H := lp.single 2 k (1 / 4)

def a (i : ℕ) : H := e none + e (some (.inl i))
def b (j : ℕ) : H := -e (some (.inr j))

theorem e_norm (k : Idx) : ‖e k‖ = 1 / 4 := by
  unfold e
  rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), Real.norm_eq_abs]
  norm_num

theorem hilbert_bound (i j : ℕ) : ‖a i - b j‖ ≤ 1 := by
  have ha : ‖a i‖ ≤ 1/4 + 1/4 := by
    unfold a
    simpa only [e_norm] using norm_add_le (e none) (e (some (.inl i)))
  have hb : ‖b j‖ = 1/4 := by rw [b, norm_neg, e_norm]
  linarith [norm_sub_le (a i) (b j)]

theorem coord (i j : ℕ) (p : ℕ × ℕ) :
    (T (a i - b j)) p =
      if p.1 < p.2 then 1 - (if p.1 = i then 2 else 0) - (if p.2 = j then 2 else 0)
      else 1 := by
  change score (a i - b j) p = _
  unfold a b score e
  simp only [lp.coeFn_sub, lp.coeFn_add, lp.coeFn_neg, Pi.sub_apply, Pi.add_apply,
    Pi.neg_apply, lp.single_apply, Pi.single_apply, Option.some.injEq, Sum.inl.injEq,
    Sum.inr.injEq, reduceCtorEq, ↓reduceIte]
  split_ifs <;> norm_num

theorem coord_bound (i j : ℕ) (p : ℕ × ℕ) :
    ‖(T (a i - b j)) p‖ ≤ if i < j then (3 : ℝ) else 1 := by
  rw [coord, Real.norm_eq_abs]
  split_ifs <;> first | norm_num; done | omega

theorem coord_witness (i j : ℕ) :
    (if i < j then (3 : ℝ) else 1) ≤ ‖T (a i - b j)‖ := by
  have h := lp.norm_apply_le_norm (show (∞ : ℝ≥0∞) ≠ 0 by simp) (T (a i - b j)) (i,j)
  rw [coord, Real.norm_eq_abs] at h
  by_cases hij : i < j <;> norm_num [hij] at h ⊢ <;> exact h

theorem cross (i j : ℕ) :
    ‖embed (a i) - embed (b j)‖ = if i < j then (3 : ℝ) else 1 := by
  rw [← map_sub, graph_norm]
  apply le_antisymm
  · apply max_le
    · split <;> linarith [hilbert_bound i j]
    · exact lp.norm_le_of_forall_le' _ (coord_bound i j)
  · exact (coord_witness i j).trans (le_max_right _ _)

end Kalton.Sharp
