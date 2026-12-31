module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Abel

/-! Primitive strings for an ordinary hard Lefschetz operator.
No algebraicity of the string projections is assumed. The inclusion is
extended by zero past the end of each string. -/
@[expose] public section
noncomputable section
namespace Nilsson.CycleRank
open Module LinearMap Finset

structure Strings (K E : Type*) [Field K] [AddCommGroup E] [Module K E] (n : ℕ) where
  L : End K E
  root : ℕ → Submodule K E
  inc : ∀ i, ℕ → root i →ₗ[K] E
  pr : ∀ i, ℕ → E →ₗ[K] root i
  step : ∀ i ≤ n, ∀ a x, L (inc i a x) = inc i (a+1) x
  stop : ∀ i ≤ n, ∀ a, n-i < a → ∀ x, inc i a x = 0
  same : ∀ i ≤ n, ∀ a ≤ n-i, ∀ x, pr i a (inc i a x) = x
  other : ∀ i ≤ n, ∀ a ≤ n-i, ∀ j ≤ n, ∀ b, (i ≠ j ∨ a ≠ b) →
    ∀ x, pr i a (inc j b x) = 0
  total : ∀ x, (∑ i ∈ range (n+1), ∑ a ∈ range (n-i+1), inc i a (pr i a x)) = x

namespace Strings
variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E] {n : ℕ}
    (S : Strings K E n)

def unit (i a b : ℕ) : End K E := (S.inc i a).comp (S.pr i b)
def piece (i : ℕ) : End K E := ∑ a ∈ range (n-i+1), S.unit i a a
def rest (i : ℕ) : End K E := 1 - ∑ j ∈ range i, S.piece j

theorem hom_ext {f g : End K E}
    (h : ∀ i ≤ n, ∀ a ≤ n-i, ∀ x, f (S.inc i a x) = g (S.inc i a x)) : f = g := by
  ext x
  rw [← S.total x,map_sum,map_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [map_sum,map_sum]
  exact sum_congr rfl fun a ha => h i (Nat.le_of_lt_succ (mem_range.mp hi))
    a (Nat.le_of_lt_succ (mem_range.mp ha)) _

theorem vec_ext {x y : E}
    (h : ∀ i ≤ n, ∀ a ≤ n-i, S.pr i a x = S.pr i a y) : x = y := by
  rw [← S.total x,← S.total y]
  refine sum_congr rfl fun i hi => sum_congr rfl fun a ha => ?_
  rw [h i (Nat.le_of_lt_succ (mem_range.mp hi)) a (Nat.le_of_lt_succ (mem_range.mp ha))]

theorem powers (i : ℕ) (hi : i ≤ n) (a b : ℕ) (x : S.root i) :
    (S.L^b) (S.inc i a x) = S.inc i (a+b) x := by
  induction b with
  | zero => simp
  | succ b ih => rw [pow_succ',mul_apply_eq_comp,ih,S.step i hi,Nat.add_assoc]

theorem rest_zero : S.rest 0 = 1 := by simp [rest]

theorem rest_succ (i : ℕ) : S.rest (i+1) = S.rest i - S.piece i := by
  rw [rest,rest,sum_range_succ,sub_add_eq_sub_sub]

theorem piece_inc (i : ℕ) (hi : i ≤ n) (j : ℕ) (hj : j ≤ n) (b : ℕ) (hb : b ≤ n-j)
    (x : S.root j) : S.piece i (S.inc j b x) = if i = j then S.inc j b x else 0 := by
  rw [piece,LinearMap.sum_apply]
  by_cases e : i = j
  · subst i
    rw [ite_eq_left rfl,sum_eq_single_of_mem b (mem_range.mpr (by omega))]
    · exact congrArg (S.inc j b) (S.same j hj b hb x)
    intro a ha he
    rw [unit,comp_apply,S.other _ hj a (Nat.le_of_lt_succ (mem_range.mp ha))
      _ hj b (Or.inr he),map_zero]
  rw [ite_eq_right e]
  apply sum_eq_zero
  intro a ha
  rw [unit,comp_apply,S.other _ hi a (Nat.le_of_lt_succ (mem_range.mp ha))
    _ hj b (Or.inl e),map_zero]

theorem rest_inc (i : ℕ) (hi : i ≤ n+1) (j : ℕ) (hj : j ≤ n) (b : ℕ) (x : S.root j) :
    S.rest i (S.inc j b x) = if i ≤ j then S.inc j b x else 0 := by
  by_cases hb : b ≤ n-j
  · rw [rest,LinearMap.sub_apply,LinearMap.sum_apply]
    have hs : (∑ a ∈ range i, S.piece a (S.inc j b x)) =
        ∑ a ∈ range i, if a = j then S.inc j b x else 0 := by
      exact sum_congr rfl fun a ha =>
        S.piece_inc a (by have := mem_range.mp ha; omega) j hj b hb x
    rw [hs,sum_ite_eq']
    simp only [mem_range,one_apply_eq_self]
    split_ifs <;> first | omega | simp
  rw [S.stop _ hj _ (Nat.lt_of_not_ge hb)]
  simp

theorem pr_piece (i : ℕ) (hi : i ≤ n) (a : ℕ) (ha : a ≤ n-i) (j : ℕ) (hj : j ≤ n)
    (x : E) : S.pr i a (S.piece j x) = if j = i then S.pr i a x else 0 := by
  rw [piece,LinearMap.sum_apply,map_sum]
  by_cases e : j = i
  · subst j
    rw [ite_eq_left rfl,sum_eq_single_of_mem a (mem_range.mpr (by omega))]
    · exact S.same i hi a ha _
    intro b _ hb
    exact S.other _ hi _ ha _ hi b (Or.inr hb.symm) _
  rw [ite_eq_right e]
  exact sum_eq_zero fun b _ => S.other _ hi _ ha _ hj b (Or.inl (Ne.symm e)) _

theorem pr_rest (i : ℕ) (hi : i ≤ n) (a : ℕ) (ha : a ≤ n-i) (j : ℕ) (hj : j ≤ n+1)
    (x : E) : S.pr i a (S.rest j x) = if j ≤ i then S.pr i a x else 0 := by
  rw [rest,LinearMap.sub_apply,map_sub,one_apply_eq_self,LinearMap.sum_apply,map_sum]
  have hs : (∑ b ∈ range j, S.pr i a (S.piece b x)) =
      ∑ b ∈ range j, if b = i then S.pr i a x else 0 :=
    sum_congr rfl fun b hb => S.pr_piece i hi a ha b (by have := mem_range.mp hb; omega) x
  rw [hs,sum_ite_eq']
  simp only [mem_range]
  split_ifs <;> first | omega | simp

end Strings
end Nilsson.CycleRank
