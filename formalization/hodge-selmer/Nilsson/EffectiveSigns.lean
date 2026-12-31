module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Sign characters and the lower bound in Proposition fourier-bound

The group of conjugations is written additively. Distinct signs are
enough for orthogonality. Surjectivity onto all sign patterns is not
required.
-/

@[expose] public section
noncomputable section
namespace Nilsson.Effective

open Finset
open scoped Classical

structure Signs (I H : Type*) [AddGroup H] where
  ε : I → H → ℝ
  sign : ∀ i g, ε i g = 1 ∨ ε i g = -1
  add : ∀ i g h, ε i (g+h) = ε i g * ε i h
  distinct : Function.Injective ε

namespace Signs

variable {I H : Type*} [AddGroup H] [Fintype H] (S : Signs I H)

theorem product (i j : I) :
    ∑ g, S.ε i g * S.ε j g = if i = j then (Fintype.card H : ℝ) else 0 := by
  by_cases e : i = j
  · subst j
    have hu (g : H) : S.ε i g * S.ε i g = 1 := by rcases S.sign i g with h|h <;> simp [h]
    simp [hu]
  rw [ite_eq_right e]
  obtain ⟨h,hh⟩ := Function.ne_iff.mp (S.distinct.ne e)
  have he : S.ε i h * S.ε j h = -1 := by
    rcases S.sign i h with h₁|h₁ <;> rcases S.sign j h with h₂|h₂ <;> simp_all
  let f := fun g => S.ε i g * S.ε j g
  have ht (g : H) : f (g+h) = -(f g) := by
    unfold f
    rw [S.add, S.add, mul_mul_mul_comm, he, mul_neg_one]
  have hs : (∑ g, f (g+h)) = ∑ g, f g := Equiv.sum_comp (Equiv.addRight h) f
  simp only [ht,sum_neg_distrib] at hs
  change ∑ g, f g = 0
  linarith

variable [Fintype I]

def exponent (m : I → ℝ) (g : H) := ∑ i, m i * S.ε i g

theorem mean_square (m : I → ℝ) :
    (∑ g, S.exponent m g ^ 2) = Fintype.card H * ∑ i, m i ^ 2 := by
  unfold exponent
  simp only [sq,sum_mul_sum]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  calc
    _ = ∑ j : I, m i * m j * ∑ g, S.ε i g * S.ε j g := by
      refine sum_congr rfl fun j _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun g _ => by ring
    _ = _ := by simp [S.product,mul_ite,mul_comm]

/-- Character independence, also when the square classes are dependent. -/
theorem independent (m : I → ℝ) (hz : ∀ g, S.exponent m g = 0) : m = 0 := by
  have he := S.mean_square m
  have hp : (Fintype.card H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hh : ∑ i, m i ^ 2 = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left hp
    rw [← he]; simp [hz]
  funext i
  exact sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hh i
    (mem_univ i))

def level (m : I → ℝ) : ℝ := univ.sup' univ_nonempty fun g => |S.exponent m g|

theorem attained (m : I → ℝ) : ∃ g, S.level m = |S.exponent m g| := by
  obtain ⟨g,_,hg⟩ := exists_mem_eq_sup' univ_nonempty (fun g => |S.exponent m g|)
  exact ⟨g,hg⟩

theorem le_level (m : I → ℝ) (g : H) : |S.exponent m g| ≤ S.level m :=
  le_sup' (fun g => |S.exponent m g|) (mem_univ g)

theorem energy (m : I → ℝ) : ∑ i, m i ^ 2 ≤ S.level m ^ 2 := by
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr Fintype.card_pos : 0 < (Fintype.card H:ℝ))
  rw [← S.mean_square]
  calc
    _ ≤ ∑ _g : H, S.level m ^ 2 := by
      apply sum_le_sum
      intro g _
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (S.le_level m g) _
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]

theorem lower [Nonempty I] (m : I → ℝ) :
    (∑ i, |m i|) / Real.sqrt (Fintype.card I) ≤ S.level m := by
  have hp : 0 < (Fintype.card I:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hc := sum_mul_sq_le_sq_mul_sq univ (fun _ : I => (1:ℝ)) (fun i => |m i|)
  simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one,sq_abs] at hc
  have hb := hc.trans (mul_le_mul_of_nonneg_left (S.energy m) hp.le)
  obtain ⟨g,hg⟩ := S.attained m
  have hn : 0 ≤ S.level m := hg.symm ▸ abs_nonneg _
  rw [div_le_iff₀ (Real.sqrt_pos.mpr hp),mul_comm]
  have ht := Real.sqrt_le_sqrt hb
  rwa [Real.sqrt_sq (sum_nonneg (fun _ _ => abs_nonneg _)), Real.sqrt_mul hp.le,
    Real.sqrt_sq hn] at ht

end Signs
end Nilsson.Effective

#print axioms Nilsson.Effective.Signs.mean_square
#print axioms Nilsson.Effective.Signs.independent
#print axioms Nilsson.Effective.Signs.lower
