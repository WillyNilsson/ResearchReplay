import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# MQCutWord

Cutting a word (finite list of natural-number weights) into two balanced pieces.

Notation: for a list `l`, `s = l.sum` is its weight and `M` is an upper bound
for all letters. When applied with `M` the maximum letter, this is exactly the
statement in the manuscript. The cut lemmas only use `∀ x ∈ l, x ≤ M`.
Positivity of the letters and nonemptiness are not needed, so the results are
stated without them, which makes them more general.

No existence of a "half crossing" is assumed. The balanced cut is
constructed by induction on the list.
-/

namespace MQCutWord

/-- Generalised inductive cut lemma with an accumulated offset `c`
(the weight of an already-read prefix). -/
theorem cut_gen (M : ℕ) : ∀ (l : List ℕ) (c : ℕ), (∀ x ∈ l, x ≤ M) → c ≤ l.sum + M →
    ∃ a b : List ℕ, l = a ++ b ∧ c + a.sum ≤ b.sum + M ∧ b.sum ≤ c + a.sum + M := by
  intro l
  induction l with
  | nil =>
    intro c _ hc
    refine ⟨[], [], rfl, ?_, ?_⟩
    · simp only [List.sum_nil] at hc ⊢
      omega
    · simp only [List.sum_nil]
      omega
  | cons x t ih =>
    intro c hle hc
    have hx : x ≤ M := hle x (by simp)
    have ht : ∀ y ∈ t, y ≤ M := fun y hy => hle y (by simp [hy])
    simp only [List.sum_cons] at hc
    by_cases h : x + t.sum ≤ c + M
    · refine ⟨[], x :: t, rfl, ?_, ?_⟩
      · simp only [List.sum_nil, List.sum_cons]
        omega
      · simp only [List.sum_nil, List.sum_cons]
        omega
    · obtain ⟨a, b, hab, h1, h2⟩ := ih (c + x) ht (by omega)
      refine ⟨x :: a, b, by rw [hab, List.cons_append], ?_, ?_⟩
      · simp only [List.sum_cons]
        omega
      · simp only [List.sum_cons]
        omega

/-- Scope: balanced cut. Every list whose letters are all `≤ M` splits as
`l = a ++ b` with `s ≤ 2 * w + M` for both piece weights `w`, where
`s = l.sum`. This is "both weights at least (s − M)/2". -/
theorem cut_half (l : List ℕ) (M : ℕ) (hle : ∀ x ∈ l, x ≤ M) :
    ∃ a b : List ℕ, l = a ++ b ∧ l.sum ≤ 2 * a.sum + M ∧ l.sum ≤ 2 * b.sum + M := by
  obtain ⟨a, b, hab, h1, h2⟩ := cut_gen M l 0 hle (Nat.zero_le _)
  refine ⟨a, b, hab, ?_, ?_⟩
  · rw [hab, List.sum_append]
    omega
  · rw [hab, List.sum_append]
    omega

/-- Scope: stricter estimate. If `3 * M < s`, there is a cut `l = a ++ b`
with `s ≤ 3 * w` for both piece weights `w`. -/
theorem cut_third (l : List ℕ) (M : ℕ) (hle : ∀ x ∈ l, x ≤ M) (h3 : 3 * M < l.sum) :
    ∃ a b : List ℕ, l = a ++ b ∧ l.sum ≤ 3 * a.sum ∧ l.sum ≤ 3 * b.sum := by
  obtain ⟨a, b, hab, h1, h2⟩ := cut_half l M hle
  exact ⟨a, b, hab, by omega, by omega⟩

/-- Scope: removal of one maximal letter. If `M ∈ l`, then
`l = p ++ M :: q` with residual weight `p.sum + q.sum = s − M`. -/
theorem remove_max (l : List ℕ) (M : ℕ) (hM : M ∈ l) :
    ∃ p q : List ℕ, l = p ++ M :: q ∧ p.sum + q.sum = l.sum - M := by
  obtain ⟨p, q, h⟩ := List.append_of_mem hM
  refine ⟨p, q, h, ?_⟩
  rw [h, List.sum_append, List.sum_cons]
  omega

end MQCutWord

#print axioms MQCutWord.cut_half
#print axioms MQCutWord.cut_third
#print axioms MQCutWord.remove_max
