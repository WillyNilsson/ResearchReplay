import Skew.Moments

/-!
The finite matrix estimate used on each finitely supported test vector.
The term r contains the first block and all seams. The horizontal projection
bound, the Gram identities and the combinatorics of the tree are hypotheses.
-/

namespace Canopy
noncomputable section
open Finset

variable {α I : Type} [Fintype α] [Fintype I]

theorem layer_pin
    {B : I → Type} [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
    (v : Equiv.Perm α) (δ p f g r : α → ℝ) (R E u w : ℝ)
    (a : ∀ i, B i → ℝ) (X : ∀ i, B i → α → ℝ)
    (m d o : I → ℝ)
    (hR : 0 ≤ R) (hE : 0 ≤ E) (hu : 0 ≤ u) (hw : 0 ≤ w)
    (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1) (hf : sq f ≤ 1) (hg : sq g ≤ 1)
    (hfg : sq (fun x => f x - g x) ≤ u^2)
    (hvf : sq (fun x => f (v x) - f x) ≤ w^2)
    (hδ : ∀ x, δ (v x) = -δ x)
    (hdecomp : ∀ x, δ x * g x = r x + ∑ i, lin (a i) (X i) x)
    (hr : sq r ≤ R^2)
    (hrm : dot r g = -(∑ x, p x * g x ^ 2))
    (ha : ∀ i, ∑ j, a i j = 0)
    (haE : (∑ i, sq (a i)) ≤ E^2)
    (hm : ∀ i j, dot (X i j) g = m i)
    (hd : ∀ i, d i ≤ 1)
    (hgram : ∀ i j k, dot (X i j) (X i k) = o i + if j = k then d i else 0)
    (hortho : ∀ i j, i ≠ j → dot (lin (a i) (X i)) (lin (a j) (X j)) = 0) :
    (∑ x, p x * f x ^ 2) ≤ (2*(R+E)+2)*u + (R+E)*w := by
  apply pin v δ p f g (R+E) u w (add_nonneg hR hE) hu hw hp hf hg hfg hvf hδ
  · have h0 : dot (fun x => ∑ i, lin (a i) (X i) x) g = 0 := by
      rw [dot_total (fun i => lin (a i) (X i))]
      exact sum_eq_zero fun i _ => centered _ _ _ (m i) (ha i) (hm i)
    rw [← hrm, ← add_zero (dot r g), ← h0]
    unfold dot
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    rw [pow_two, ← mul_assoc, hdecomp, add_mul]
  · have he : sq (fun x => ∑ i, lin (a i) (X i) x) ≤ E^2 := by
      rw [orthogonal (fun i => lin (a i) (X i)) hortho]
      refine le_trans (sum_le_sum ?_) haE
      intro i _
      rw [← dot_self, gram _ _ _ _ _ _ (ha i) (hgram i), dot_self]
      exact mul_le_of_le_one_left (sum_nonneg fun _ _ => sq_nonneg _) (hd i)
    simp only [hdecomp]
    exact sq_add _ _ _ _ hR hE hr he

end
end Canopy
