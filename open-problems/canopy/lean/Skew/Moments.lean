import Skew.Canopy

/-!
Second moments of layer imbalances. Occupation vectors may include the
square root of their probability as a factor. The Gram hypothesis is exactly
the two-orbit shape obtained by averaging doubly transitive permutations.
-/

namespace Canopy
noncomputable section
open Finset

variable {α I J : Type} [Fintype α] [Fintype I] [Fintype J]

def dot (x y : α → ℝ) : ℝ := ∑ t, x t * y t

def lin (a : I → ℝ) (X : I → α → ℝ) (t : α) : ℝ := ∑ i, a i * X i t

lemma dot_symm (x y : α → ℝ) : dot x y = dot y x := by
  simp only [dot, mul_comm]

lemma dot_self (x : α → ℝ) : dot x x = sq x := by
  simp only [dot,sq,pow_two]

lemma dot_lin (a : I → ℝ) (X : I → α → ℝ) (y : α → ℝ) :
    dot (lin a X) y = ∑ i, a i * dot (X i) y := by
  unfold dot lin
  simp only [sum_mul,mul_sum, mul_assoc]
  rw [sum_comm]

lemma centered (a : I → ℝ) (X : I → α → ℝ) (y : α → ℝ) (m : ℝ)
    (ha : ∑ i, a i = 0) (hm : ∀ i, dot (X i) y = m) : dot (lin a X) y = 0 := by
  rw [dot_lin]
  simp only [hm,← sum_mul,ha,zero_mul]

lemma independent (a : I → ℝ) (X : I → α → ℝ) (b : J → ℝ) (Y : J → α → ℝ)
    (m : J → ℝ) (ha : ∑ i, a i = 0) (hm : ∀ i j, dot (X i) (Y j) = m j) :
    dot (lin a X) (lin b Y) = 0 := by
  rw [dot_symm,dot_lin]
  apply sum_eq_zero
  intro j _
  rw [dot_symm, centered a X (Y j) (m j) ha (fun i => hm i j),mul_zero]

theorem gram [DecidableEq I] (a b : I → ℝ) (X Y : I → α → ℝ)
    (d o : ℝ) (ha : ∑ i, a i = 0)
    (hm : ∀ i j, dot (X i) (Y j) = o + if i = j then d else 0) :
    dot (lin a X) (lin b Y) = d * dot a b := by
  have h (j : I) : dot (lin a X) (Y j) = a j * d := by
    rw [dot_lin]
    simp only [hm,mul_add,sum_add_distrib,← sum_mul,ha,zero_mul,zero_add]
    simp
  rw [dot_symm,dot_lin]
  unfold dot
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  change b j * dot (Y j) (lin a X) = _
  rw [dot_symm,h]
  ring

lemma dot_total (X : I → α → ℝ) (y : α → ℝ) :
    dot (fun t => ∑ i, X i t) y = ∑ i, dot (X i) y := by
  simp only [dot,sum_mul]
  rw [sum_comm]

lemma orthogonal (X : I → α → ℝ) (h : ∀ i j, i ≠ j → dot (X i) (X j) = 0) :
    sq (fun t => ∑ i, X i t) = ∑ i, sq (X i) := by
  classical
  rw [← dot_self,dot_total]
  apply sum_congr rfl
  intro i _
  rw [dot_symm,dot_total, sum_eq_single i]
  · exact dot_self (X i)
  · exact fun j _ hji => h j i hji
  · simp

end
end Canopy
