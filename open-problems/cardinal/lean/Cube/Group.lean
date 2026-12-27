import Cube.Cut
import Cube.Telescope

/-! Quadratic bounds for charges on one level, and the step of the summation. -/

namespace Cube.Flux

open Finset Real

variable {M : Type*} {g : Finset M} {f D S : M → ℝ} {a b θ u : ℝ}

lemma lower (hg : g.Nonempty) (he : ∑ z ∈ g, f z = a-b) :
    (a-b)^2 / g.card ≤ ∑ z ∈ g, f z ^ 2 := by
  have hn : (0 : ℝ) < g.card := by exact_mod_cast card_pos.mpr hg
  rw [div_le_iff₀ hn, ← he]
  simpa using sum_mul_sq_le_sq_mul_sq g f (fun _ => (1 : ℝ))

lemma split_sq (x : ℝ) : x^2 = (max x 0)^2 + (max (-x) 0)^2 := by
  rcases le_total x 0 with h|h
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
    ring
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    ring

lemma split_sum (x : ℝ) : max (-x) 0 = max x 0 - x := by
  rcases le_total x 0 with h|h
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
    ring
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    ring

lemma one_sign (ha : ∑ z ∈ g, max (f z) 0 ≤ a) :
    ∑ z ∈ g, (max (f z) 0)^2 ≤ a^2 := by
  have hi : ∀ z ∈ g, 0 ≤ max (f z) 0 := fun _ _ => le_max_right _ _
  exact (sum_sq_le_sq_sum_of_nonneg hi).trans (pow_le_pow_left₀ (sum_nonneg hi) ha 2)

lemma upper (ha : ∑ z ∈ g, max (f z) 0 ≤ a)
    (he : ∑ z ∈ g, f z = a-b) : ∑ z ∈ g, f z ^ 2 ≤ quota g.card a b := by
  unfold quota
  split_ifs with h
  · obtain ⟨z, rfl⟩ := card_eq_one.mp h
    simp [← he]
  have hb : ∑ z ∈ g, max (-f z) 0 ≤ b := by
    simp_rw [split_sum, sum_sub_distrib, he]
    linarith
  calc
    _ = ∑ z ∈ g, ((max (f z) 0)^2 + (max (-f z) 0)^2) :=
      sum_congr rfl fun z _ => split_sq _
    _ ≤ _ := by
      rw [sum_add_distrib]
      exact add_le_add (one_sign ha) (one_sign (f := fun z => -f z) hb)

lemma step (h : Angle θ) (hg : g.Nonempty) (he : g.card * θ < π)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u) (hv : u + g.card * θ ≤ π)
    (hz : u = 0 → a = 0) (hp : u + g.card * θ = π → b = 0)
    (hd : ∑ z ∈ g, D z = a-b) (hs : ∑ z ∈ g, S z = a-b)
    (hm : ∑ z ∈ g, max (S z) 0 ≤ a) :
    boundary θ (u + g.card * θ) b - boundary θ u a ≤
      (∑ z ∈ g, D z ^ 2) - sin θ ^ 2 * ∑ z ∈ g, S z ^ 2 :=
  (segment h (card_pos.mpr hg) he ha hb hu hv hz hp).trans
    (sub_le_sub (lower hg hd) (mul_le_mul_of_nonneg_left (upper hm hs) (sq_nonneg _)))

end Cube.Flux
