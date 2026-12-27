import Skew.Imports

/-!
Finite-support spectral calculation for the canopy construction.
The functions f and g denote a test vector and its horizontal projection.
The hypotheses are inequalities on their squared norms, the drift formula,
and a horizontal second-moment bound. The conclusion bounds the mass at
the chosen point with no dependence on the state space cardinality.
-/

namespace Canopy
noncomputable section
open Finset

variable {α : Type} [Fintype α]

def sq (f : α → ℝ) : ℝ := ∑ x, (f x)^2

lemma cauchy (f g : α → ℝ) (u w : ℝ) (hu : 0 ≤ u) (hw : 0 ≤ w)
    (hf : sq f ≤ u^2) (hg : sq g ≤ w^2) :
    (∑ x, f x * g x) ≤ u * w := by
  apply le_of_sq_le_sq _ (mul_nonneg hu hw)
  rw [mul_pow]
  exact (sum_mul_sq_le_sq_mul_sq univ f g).trans
    (mul_le_mul hf hg (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))

lemma sq_add (f g : α → ℝ) (u w : ℝ) (hu : 0 ≤ u) (hw : 0 ≤ w)
    (hf : sq f ≤ u^2) (hg : sq g ≤ w^2) :
    sq (fun x => f x + g x) ≤ (u+w)^2 := by
  have h : sq (fun x => f x + g x) =
      sq f + sq g + 2 * ∑ x, f x * g x := by
    unfold sq
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    ring
  rw [h]
  nlinarith only [hf,hg,cauchy f g u w hu hw hf hg]

lemma sq_neg (f : α → ℝ) : sq (fun x => -f x) = sq f := by
  simp [sq]

lemma sq_equiv (v : Equiv.Perm α) (f : α → ℝ) : sq (fun x => f (v x)) = sq f :=
  Equiv.sum_comp v (fun x => f x ^ 2)

lemma weighted_sq (p f : α → ℝ) (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1) :
    sq (fun x => p x * f x) ≤ sq f := by
  apply sum_le_sum
  intro x _
  rw [mul_pow]
  have hx := hp x
  exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [hx.1, hx.2])

lemma mass_error (p f g : α → ℝ) (u : ℝ) (hu : 0 ≤ u)
    (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1) (hf : sq f ≤ 1) (hg : sq g ≤ 1)
    (hfg : sq (fun x => f x - g x) ≤ u^2) :
    (∑ x, p x * f x ^ 2) - (∑ x, p x * g x ^ 2) ≤ 2*u := by
  have h := sq_add _ _ 1 1 (by norm_num) (by norm_num)
    ((weighted_sq p f hp).trans (by simpa using hf))
    ((weighted_sq p g hp).trans (by simpa using hg))
  have hcs := cauchy _ _ u (1+1) hu (by norm_num) hfg h
  convert hcs using 1
  · rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro x _
    ring
  · ring

lemma drift (v : Equiv.Perm α) (δ g : α → ℝ) (C w : ℝ)
    (hc : 0 ≤ C) (hw : 0 ≤ w)
    (hδ : ∀ x, δ (v x) = -δ x)
    (hC : sq (fun x => δ x * g x) ≤ C^2)
    (hvg : sq (fun x => g (v x) - g x) ≤ w^2) :
    -(∑ x, δ x * g x ^ 2) ≤ C*w := by
  have hc' : sq (fun x => δ x * g (v x)) ≤ C^2 := by
    rw [← sq_equiv v] at hC
    simpa only [hδ,neg_mul,sq_neg] using hC
  have h := sq_add _ _ C C hc hc hc' hC
  have hcs := cauchy _ _ w (C+C) hw (by positivity) hvg h
  have hid : (∑ x, (g (v x) - g x) * (δ x * g (v x) + δ x * g x)) =
      -2 * ∑ x, δ x * g x ^ 2 := by
    calc
      _ = -(∑ x, δ (v x) * g (v x)^2) - ∑ x, δ x * g x^2 := by
        rw [← sum_neg_distrib, ← sum_sub_distrib]
        apply sum_congr rfl
        intro x _
        rw [hδ]
        ring
      _ = _ := by
        rw [Equiv.sum_comp v (fun x => δ x * g x ^ 2)]
        ring
  rw [hid] at hcs
  linarith

theorem pin (v : Equiv.Perm α) (δ p f g : α → ℝ) (C u w : ℝ)
    (hc : 0 ≤ C) (hu : 0 ≤ u) (hw : 0 ≤ w)
    (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1) (hf : sq f ≤ 1) (hg : sq g ≤ 1)
    (hfg : sq (fun x => f x - g x) ≤ u^2)
    (hvf : sq (fun x => f (v x) - f x) ≤ w^2)
    (hδ : ∀ x, δ (v x) = -δ x)
    (hmean : (∑ x, δ x * g x ^ 2) = -(∑ x, p x * g x ^ 2))
    (hC : sq (fun x => δ x * g x) ≤ C^2) :
    (∑ x, p x * f x ^ 2) ≤ (2*C+2)*u + C*w := by
  have he : sq (fun x => -(f (v x) - g (v x))) ≤ u^2 := by
    rw [sq_neg, sq_equiv v (fun y => f y - g y)]
    exact hfg
  have hvg : sq (fun x => g (v x) - g x) ≤ (u+w+u)^2 := by
    have h := sq_add _ _ (u+w) u (by positivity) hu
      (sq_add _ _ u w hu hw he hvf) hfg
    convert h using 2
    funext x
    ring
  have hd := drift v δ g C _ hc (by positivity) hδ hC hvg
  rw [hmean,neg_neg] at hd
  linarith only [hd, mass_error p f g u hu hp hf hg hfg]

end
end Canopy
