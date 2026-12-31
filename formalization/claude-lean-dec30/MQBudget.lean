import MaureyVariableSignSystem

open scoped BigOperators

namespace MQBudget

open Maurey

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Joint second moment of the test component `c`. First take the
list-dependent mean over fair signs on that list's own sign space, then the
outer mean over the list law. The outcome sizes and dimensions may vary
with the list. -/
noncomputable def jointSecond {m j : ℕ} (law : FiniteLaw (Fin m))
    (lists : Fin m → VariableSignList E H j) (A : ℝ) (c : SignList.TestIndex j) : ℝ :=
  law.mean (fun s => (lists s).list.signs.mean
    (fun t => ((lists s).list.components A c (fairSign t))^2))

/-- Summing the joint second moments over all components recovers the outer
mean of the per-list `componentSecond`. -/
theorem sum_jointSecond {m j : ℕ} (law : FiniteLaw (Fin m))
    (lists : Fin m → VariableSignList E H j) (A : ℝ) :
    ∑ c, jointSecond law lists A c =
      law.mean (fun s => (lists s).list.componentSecond A) := by
  unfold jointSecond
  exact (law.mean_sum (fun c s => (lists s).list.signs.mean
    (fun t => ((lists s).list.components A c (fairSign t))^2))).symm

/-- For nonnegative reals, the sum of squares is at most the square of the sum. -/
theorem sum_sq_le_sq_sum {ι : Type*} [Fintype ι] (b : ι → ℝ) (hb0 : ∀ c, 0 ≤ b c) :
    ∑ c, b c ^ 2 ≤ (∑ c, b c) ^ 2 := by
  rw [sq (∑ c, b c), Finset.sum_mul]
  apply Finset.sum_le_sum
  intro c _
  rw [sq]
  exact mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (fun d _ => hb0 d) (Finset.mem_univ c)) (hb0 c)

/-- Budget (sign:budget), abstract form. With root-mean-square bounds
`b c ≥ 0` satisfying `jointSecond c ≤ b c ^ 2` and `∑ b c < 1/400`, the outer
mean of `componentSecond` is below `1/400^2`, hence below `1`. -/
theorem budget {m j : ℕ} (law : FiniteLaw (Fin m))
    (lists : Fin m → VariableSignList E H j) (A : ℝ)
    (b : SignList.TestIndex j → ℝ) (hb0 : ∀ c, 0 ≤ b c)
    (hsq : ∀ c, jointSecond law lists A c ≤ b c ^ 2)
    (hsum : ∑ c, b c < 1 / 400) :
    law.mean (fun s => (lists s).list.componentSecond A) < (1 / 400 : ℝ) ^ 2 ∧
      law.mean (fun s => (lists s).list.componentSecond A) < 1 := by
  rw [← sum_jointSecond]
  have h1 : ∑ c, jointSecond law lists A c ≤ ∑ c, b c ^ 2 :=
    Finset.sum_le_sum fun c _ => hsq c
  have h2 := sum_sq_le_sq_sum b hb0
  have hS0 : 0 ≤ ∑ c, b c := Finset.sum_nonneg fun c _ => hb0 c
  have h3 : (∑ c, b c) ^ 2 < (1 / 400 : ℝ) ^ 2 := by nlinarith
  have hlt : ∑ c, jointSecond law lists A c < (1 / 400 : ℝ) ^ 2 := by linarith
  refine ⟨hlt, ?_⟩
  have h4 : (1 / 400 : ℝ) ^ 2 < 1 := by norm_num
  linarith

/-- Bounds indexed by the three base terms and by `η_h`, used for both the
comparison and the spatial component at label `h ≤ j`. -/
def pairBound {j : ℕ} (base : Fin 3 → ℝ) (eta : Fin (j + 1) → ℝ) :
    SignList.TestIndex j → ℝ
  | .inl k => base k
  | .inr (.inl h) => eta h
  | .inr (.inr h) => eta h

theorem sum_pairBound {j : ℕ} (base : Fin 3 → ℝ) (eta : Fin (j + 1) → ℝ) :
    ∑ c, pairBound base eta c = ∑ k, base k + (∑ h, eta h + ∑ h, eta h) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  rfl

/-- Budget (sign:budget) in the manuscript's form. The three base terms have
root-mean-square bounds summing to less than `1/800`. Each comparison and
spatial component at label `h ≤ j` has bound `η_h`, where `∑ η_h < 1/1600`.
Then the joint mean of `componentSecond` is below `(1/800 + 2∑η)^2`, below
`1/400^2`, and hence below `1`. Arbitrary list-dependent outcome sizes are
allowed. -/
theorem budget_base_eta {m j : ℕ} (law : FiniteLaw (Fin m))
    (lists : Fin m → VariableSignList E H j) (A : ℝ)
    (base : Fin 3 → ℝ) (eta : Fin (j + 1) → ℝ)
    (hbase0 : ∀ k, 0 ≤ base k) (heta0 : ∀ h, 0 ≤ eta h)
    (hbase : ∀ k, jointSecond law lists A (.inl k) ≤ base k ^ 2)
    (hcomp : ∀ h, jointSecond law lists A (.inr (.inl h)) ≤ eta h ^ 2)
    (hspat : ∀ h, jointSecond law lists A (.inr (.inr h)) ≤ eta h ^ 2)
    (hbaseSum : ∑ k, base k < 1 / 800) (hetaSum : ∑ h, eta h < 1 / 1600) :
    law.mean (fun s => (lists s).list.componentSecond A) < (1 / 400 : ℝ) ^ 2 ∧
      law.mean (fun s => (lists s).list.componentSecond A) < 1 := by
  apply budget law lists A (pairBound base eta)
  · intro c
    rcases c with k | h | h
    · exact hbase0 k
    · exact heta0 h
    · exact heta0 h
  · intro c
    rcases c with k | h | h
    · exact hbase k
    · exact hcomp h
    · exact hspat h
  · rw [sum_pairBound]
    linarith

#print axioms MQBudget.sum_jointSecond
#print axioms MQBudget.budget
#print axioms MQBudget.budget_base_eta

end MQBudget
