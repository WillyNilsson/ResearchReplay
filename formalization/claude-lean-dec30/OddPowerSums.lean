import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# OddPowerSums

The positive power-sums lemma behind the rank count in Section 4.

Two finite lists of elements of a characteristic-zero field may have equal sums of
every positive power. Then each nonzero value occurs equally often in both lists.
Consequently the two lists have the same number of nonzero entries.

The proof does not use Newton's identities. It also does not use equality of the
zeroth moments, i.e. of the lengths. Fix a nonzero `α` and test both lists against
`t * ∏_{β ∈ B} (t - β)`, where `B` lists all entries different from `α`.
-/

namespace OddPowerSums

variable {K : Type*} [Field K]

/-- Linearity of list sums for `f - c • g`. -/
lemma sum_map_sub_smul (l : List K) (f g : K → K) (c : K) :
    (l.map (fun x => f x - c * g x)).sum = (l.map f).sum - c * (l.map g).sum := by
  induction l with
  | nil => simp
  | cons y l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

/-- Equal positive power sums give equal sums of `x^(k+1) * ∏_{b ∈ B} (x - b)`.
The proof is by induction on the list `B`. -/
lemma moments (l1 l2 : List K)
    (h : ∀ k : ℕ, 0 < k → (l1.map (fun x => x ^ k)).sum = (l2.map (fun x => x ^ k)).sum)
    (B : List K) : ∀ k : ℕ,
    (l1.map (fun x => x ^ (k + 1) * (B.map (fun b => x - b)).prod)).sum
      = (l2.map (fun x => x ^ (k + 1) * (B.map (fun b => x - b)).prod)).sum := by
  induction B with
  | nil =>
    intro k
    simpa using h (k + 1) (Nat.succ_pos k)
  | cons β B ih =>
    intro k
    have key : ∀ l : List K,
        (l.map (fun x => x ^ (k + 1) * ((β :: B).map (fun b => x - b)).prod)).sum
          = (l.map (fun x => x ^ (k + 1 + 1) * (B.map (fun b => x - b)).prod
                - β * (x ^ (k + 1) * (B.map (fun b => x - b)).prod))).sum := by
      intro l
      apply congrArg
      apply congrArg (fun F => List.map F l)
      funext x
      simp only [List.map_cons, List.prod_cons]
      ring
    rw [key l1, key l2, sum_map_sub_smul, sum_map_sub_smul, ih (k + 1), ih k]

/-- A sum over a list of a function vanishing off `α` counts the occurrences of `α`. -/
lemma sum_map_eq_count [DecidableEq K] (l : List K) (f : K → K) (α : K)
    (h : ∀ x ∈ l, x ≠ α → f x = 0) :
    (l.map f).sum = (l.count α : K) * f α := by
  induction l with
  | nil => simp
  | cons y l ih =>
    have ih' := ih (fun x hx hne => h x (List.mem_cons_of_mem _ hx) hne)
    rw [List.map_cons, List.sum_cons, ih']
    by_cases hy : y = α
    · rw [hy]
      have hc : (List.count α (α :: l) : K) = (List.count α l : K) + 1 := by
        simp
      rw [hc]
      ring
    · have hc : List.count α (y :: l) = List.count α l := by
        simp [hy]
      rw [h y (List.mem_cons_self ..) hy, hc]
      ring

/-- The test function `t * ∏_{b ∈ B} (t - b)`. -/
def weight (B : List K) (x : K) : K := x * (B.map (fun b => x - b)).prod

/-- Scope: main lemma. Finite lists over a characteristic-zero field with equal sums of
every positive power have the same multiplicity of each nonzero value. -/
theorem count_eq_of_power_sums [DecidableEq K] [CharZero K] (l1 l2 : List K)
    (h : ∀ k : ℕ, 0 < k → (l1.map (fun x => x ^ k)).sum = (l2.map (fun x => x ^ k)).sum)
    (α : K) (hα : α ≠ 0) : l1.count α = l2.count α := by
  obtain ⟨B, hB⟩ : ∃ B : List K, B = (l1 ++ l2).filter (fun b => b ≠ α) := ⟨_, rfl⟩
  have hBmem : ∀ y, y ∈ B ↔ y ∈ l1 ++ l2 ∧ y ≠ α := by
    intro y
    rw [hB, List.mem_filter]
    simp
  have hz : ∀ x ∈ l1 ++ l2, x ≠ α → weight B x = 0 := by
    intro x hx hne
    by_cases h0 : x = 0
    · simp [weight, h0]
    · have hxB : x ∈ B := (hBmem x).mpr ⟨hx, hne⟩
      have hp : (B.map (fun b => x - b)).prod = 0 :=
        List.prod_eq_zero (List.mem_map.mpr ⟨x, hxB, sub_self x⟩)
      unfold weight
      rw [hp, mul_zero]
  have hfα : weight B α ≠ 0 := by
    unfold weight
    apply mul_ne_zero hα
    intro hp
    obtain ⟨y, hy, hy0⟩ := List.mem_map.mp ((List.prod_eq_zero_iff).mp hp)
    have hyα := ((hBmem y).mp hy).2
    exact hyα (sub_eq_zero.mp hy0).symm
  have hw : (fun x : K => x ^ (0 + 1) * (B.map (fun b => x - b)).prod) = weight B := by
    funext x
    simp only [weight]
    ring
  have hm := moments l1 l2 h B 0
  rw [hw] at hm
  have e1 := sum_map_eq_count l1 (weight B) α
    (fun x hx hne => hz x (List.mem_append_left _ hx) hne)
  have e2 := sum_map_eq_count l2 (weight B) α
    (fun x hx hne => hz x (List.mem_append_right _ hx) hne)
  rw [e1, e2] at hm
  have hc : (l1.count α : K) = l2.count α := mul_right_cancel₀ hfα hm
  exact_mod_cast hc

/-- Filtering out zeros does not change the multiplicity of a nonzero value. -/
lemma count_filter_ne_zero [DecidableEq K] (l : List K) (a : K) (ha : a ≠ 0) :
    (l.filter (fun x => x ≠ 0)).count a = l.count a := by
  induction l with
  | nil => simp
  | cons y l ih =>
    by_cases hy : y = 0
    · subst hy
      have h0a : (0 : K) ≠ a := Ne.symm ha
      rw [List.filter_cons_of_neg (by simp), ih]
      simp [List.count_cons, h0a]
    · rw [List.filter_cons_of_pos (by simpa using hy), List.count_cons, List.count_cons, ih]

/-- Scope: corollary. Under the same hypothesis, the lists of nonzero entries are
permutations of each other. In particular they contain equally many nonzero entries. -/
theorem nonzero_count_eq [DecidableEq K] [CharZero K] (l1 l2 : List K)
    (h : ∀ k : ℕ, 0 < k → (l1.map (fun x => x ^ k)).sum = (l2.map (fun x => x ^ k)).sum) :
    (l1.filter (fun x => x ≠ 0)).length = (l2.filter (fun x => x ≠ 0)).length := by
  apply List.Perm.length_eq
  rw [List.perm_iff_count]
  intro a
  by_cases ha : a = 0
  · have h1 : List.count a (l1.filter (fun x => x ≠ 0)) = 0 :=
      List.count_eq_zero.mpr (by simp [ha])
    have h2 : List.count a (l2.filter (fun x => x ≠ 0)) = 0 :=
      List.count_eq_zero.mpr (by simp [ha])
    rw [h1, h2]
  · rw [count_filter_ne_zero l1 a ha, count_filter_ne_zero l2 a ha]
    exact count_eq_of_power_sums l1 l2 h a ha

end OddPowerSums

#print axioms OddPowerSums.count_eq_of_power_sums
#print axioms OddPowerSums.nonzero_count_eq
