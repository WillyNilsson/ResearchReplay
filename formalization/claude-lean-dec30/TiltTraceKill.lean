import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

-- Scope: this file formalizes only the linear-algebra "compression step".
-- An array A has input indices (i, s) ∈ I × S and output indices (j, t) ∈ J × T.
-- Its Gram matrix is  M i i' = ∑_{s,j,t} A i s j t * A i' s j t.
-- Main result: M u = 0  ↔  A (u ⊗ v) = 0 for every v : S → ℝ.
-- The Hodge-theoretic setting of the manuscript (algebraic correspondences,
-- polarizations, partial traces) is outside the scope and is not formalized.
-- No hypothesis such as u ≠ 0 or ‖u‖ = 1 is used on either side.

namespace TiltTraceKill

open Finset

variable {I S J T : Type*} [Fintype I] [Fintype S] [Fintype J] [Fintype T]

/-- Gram matrix `M i i' = ∑ s j t, A i s j t * A i' s j t`. -/
def gram (A : I → S → J → T → ℝ) (i i' : I) : ℝ :=
  ∑ s, ∑ j, ∑ t, A i s j t * A i' s j t

/-- Partial contraction of `A` with `u` over the `I` index. -/
def contract (A : I → S → J → T → ℝ) (u : I → ℝ) (s : S) (j : J) (t : T) : ℝ :=
  ∑ i, A i s j t * u i

/-- The image of `u ⊗ v` under the array `A`, as a vector indexed by `(j, t)`. -/
def applyArr (A : I → S → J → T → ℝ) (u : I → ℝ) (v : S → ℝ) (j : J) (t : T) : ℝ :=
  ∑ i, ∑ s, A i s j t * (u i * v s)

lemma sum_comm4 {X : Type*} [Fintype X] (f : X → S → J → T → ℝ) :
    ∑ x, ∑ s, ∑ j, ∑ t, f x s j t = ∑ s, ∑ j, ∑ t, ∑ x, f x s j t := by
  calc ∑ x, ∑ s, ∑ j, ∑ t, f x s j t = ∑ s, ∑ x, ∑ j, ∑ t, f x s j t := Finset.sum_comm
    _ = ∑ s, ∑ j, ∑ x, ∑ t, f x s j t :=
        Finset.sum_congr rfl (fun s _ => Finset.sum_comm)
    _ = ∑ s, ∑ j, ∑ t, ∑ x, f x s j t :=
        Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun j _ => Finset.sum_comm))

lemma gram_mul (A : I → S → J → T → ℝ) (u : I → ℝ) (i : I) :
    ∑ i', gram A i i' * u i' = ∑ s, ∑ j, ∑ t, A i s j t * contract A u s j t := by
  unfold gram contract
  calc ∑ i', (∑ s, ∑ j, ∑ t, A i s j t * A i' s j t) * u i'
      = ∑ i', ∑ s, ∑ j, ∑ t, A i s j t * (A i' s j t * u i') := by
        simp only [Finset.sum_mul, mul_assoc]
    _ = ∑ s, ∑ j, ∑ t, ∑ i', A i s j t * (A i' s j t * u i') :=
        sum_comm4 (fun i' s j t => A i s j t * (A i' s j t * u i'))
    _ = ∑ s, ∑ j, ∑ t, A i s j t * ∑ i', A i' s j t * u i' := by
        simp only [Finset.mul_sum]

lemma quad_eq (A : I → S → J → T → ℝ) (u : I → ℝ) :
    ∑ i, u i * ∑ i', gram A i i' * u i' = ∑ s, ∑ j, ∑ t, contract A u s j t ^ 2 := by
  calc ∑ i, u i * ∑ i', gram A i i' * u i'
      = ∑ i, u i * ∑ s, ∑ j, ∑ t, A i s j t * contract A u s j t :=
        Finset.sum_congr rfl (fun i _ => by rw [gram_mul])
    _ = ∑ i, ∑ s, ∑ j, ∑ t, u i * (A i s j t * contract A u s j t) := by
        simp only [Finset.mul_sum]
    _ = ∑ s, ∑ j, ∑ t, ∑ i, u i * (A i s j t * contract A u s j t) :=
        sum_comm4 (fun i s j t => u i * (A i s j t * contract A u s j t))
    _ = ∑ s, ∑ j, ∑ t, contract A u s j t ^ 2 := by
        refine Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl
          (fun j _ => Finset.sum_congr rfl (fun t _ => ?_)))
        calc ∑ i, u i * (A i s j t * contract A u s j t)
            = (∑ i, A i s j t * u i) * contract A u s j t := by
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl (fun i _ => by ring)
          _ = contract A u s j t ^ 2 := by
              rw [sq]
              rfl

-- Principal theorem (compression step in bases): the Gram matrix M of A kills u
-- if and only if A sends u ⊗ v to zero for every v on S.
theorem compression (A : I → S → J → T → ℝ) (u : I → ℝ) :
    (∀ i, ∑ i', gram A i i' * u i' = 0) ↔
      ∀ (v : S → ℝ) (j : J) (t : T), applyArr A u v j t = 0 := by
  constructor
  · intro hM v j t
    have h3 : ∑ s, ∑ j, ∑ t, contract A u s j t ^ 2 = 0 := by
      rw [← quad_eq]
      exact Finset.sum_eq_zero (fun i _ => by rw [hM i, mul_zero])
    have hB : ∀ s j t, contract A u s j t = 0 := by
      intro s j t
      have hs := (Finset.sum_eq_zero_iff_of_nonneg (fun s _ => Finset.sum_nonneg
        (fun j _ => Finset.sum_nonneg (fun t _ => sq_nonneg (contract A u s j t))))).mp
        h3 s (Finset.mem_univ s)
      have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Finset.sum_nonneg
        (fun t _ => sq_nonneg (contract A u s j t)))).mp hs j (Finset.mem_univ j)
      have ht := (Finset.sum_eq_zero_iff_of_nonneg
        (fun t _ => sq_nonneg (contract A u s j t))).mp hj t (Finset.mem_univ t)
      exact pow_eq_zero_iff (two_ne_zero) |>.mp ht
    unfold applyArr
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro s _
    have : ∑ i, A i s j t * (u i * v s) = contract A u s j t * v s := by
      rw [contract, Finset.sum_mul]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    rw [this, hB, zero_mul]
  · intro h i
    classical
    have hB : ∀ s j t, contract A u s j t = 0 := by
      intro s j t
      have hrow : ∀ i, ∑ s', A i s' j t * (u i * (if s' = s then (1:ℝ) else 0))
          = A i s j t * u i := by
        intro i
        rw [Finset.sum_eq_single s]
        · simp
        · intro b _ hb
          simp [hb]
        · intro hs
          exact absurd (Finset.mem_univ s) hs
      have e : applyArr A u (fun s' => if s' = s then (1:ℝ) else 0) j t
          = contract A u s j t := by
        unfold applyArr contract
        exact Finset.sum_congr rfl (fun i _ => hrow i)
      rw [← e]
      exact h _ j t
    rw [gram_mul]
    exact Finset.sum_eq_zero (fun s _ => Finset.sum_eq_zero
      (fun j _ => Finset.sum_eq_zero (fun t _ => by rw [hB, mul_zero])))

end TiltTraceKill

#print axioms TiltTraceKill.compression
