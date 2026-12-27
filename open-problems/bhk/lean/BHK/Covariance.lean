import BHK.Table
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace BHK
open E
open scoped Classical

abbrev Test := Set E → Set E → ℝ

/-- Increasing in the first forward cluster and decreasing in the second. -/
def Signed (f : Test) : Prop :=
  ∀ ⦃A B C D : Set E⦄, A ⊆ C → D ⊆ B → f A B ≤ f C D

def left : Test := fun A _ => if X ∈ A then 1 else 0
def right : Test := fun _ B => if Y ∈ B then 0 else 1

theorem signed_left : Signed left := by
  intro A B C D h _
  by_cases hx : X ∈ A
  · simp [left, hx, h hx]
  · simp [left, hx]
    split <;> simp

theorem signed_right : Signed right := by
  intro A B C D _ h
  by_cases hy : Y ∈ D
  · simp [right, hy, h hy]
  · simp [right, hy]
    split <;> simp

def moment (p : E → ℝ) (f : Test) : ℝ :=
  ∑ ω, if Q ω then weight p ω * f (cluster ω V.s) (cluster ω V.t) else 0

def conditional (p : E → ℝ) (f : Test) : ℝ := moment p f / mass p Q

def covariance (p : E → ℝ) (f g : Test) : ℝ :=
  conditional p (fun A B => f A B * g A B) - conditional p f * conditional p g

variable (p : E → ℝ)

theorem mass_Q : mass p Q =
    table p false false + table p false true + table p true false + table p true true := by
  simp only [table, mass, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ω _
  cases hx : ω X <;> cases hy : ω Y <;> simp [matchPair, hx, hy]

theorem moment_left : moment p left = table p true false + table p true true := by
  simp only [moment, table, mass, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ω _
  cases hx : ω X <;> cases hy : ω Y <;> simp [left, x_iff, matchPair, hx, hy]

theorem moment_right : moment p right = table p false false + table p true false := by
  simp only [moment, table, mass, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ω _
  cases hx : ω X <;> cases hy : ω Y <;> simp [right, y_iff, matchPair, hx, hy]

theorem moment_product : moment p (fun A B => left A B * right A B) =
    table p true false := by
  unfold moment table mass
  apply Finset.sum_congr rfl
  intro ω _
  cases hx : ω X <;> cases hy : ω Y <;> simp [left, right, x_iff, y_iff, matchPair, hx, hy]

theorem determinant (hQ : 0 < mass p Q) :
    covariance p left right =
    (table p false true * table p true false - table p false false * table p true true)
      / (mass p Q)^2 := by
  unfold covariance conditional
  rw [moment_product, moment_left, moment_right]
  field_simp
  rw [mass_Q]
  ring

/-- Conditional covariance, with no equality assumptions on the opening probabilities. -/
theorem general_formula (hQ : 0 < mass p Q) :
    covariance p left right =
    p X * (1 - p X) * p Y * (1 - p Y) * p bridge *
      (1 - p ua * p stA - p vb * p stB + p bridge * p ua * p stA * p vb * p stB)
       / (mass p Q)^2 := by
  rw [determinant p hQ]
  simp only [table_eq, face, avoid, if_true, Bool.false_eq_true, if_false]
  ring

end BHK
