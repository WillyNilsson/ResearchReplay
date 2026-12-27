import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Discrete ℓ₁ distance and periodic colorings. -/

namespace Scale
abbrev Point (k : ℕ) := Fin k → ℤ
variable {k : ℕ}

def rho (x y : Point k) : ℕ := ∑ j, (x j - y j).natAbs

def Chain {C : Type} (L : ℕ) (f : Point k → C) : Point k → Point k → Prop :=
  Relation.ReflTransGen fun x y ↦ f x = f y ∧ rho x y ≤ L

def Colored (k L q D : ℕ) : Prop :=
  ∃ f : Point k → Fin q, ∀ x y, Chain L f x y → rho x y ≤ D

def Periodic (k L q D P : ℕ) : Prop :=
  ∃ f : Point k → Fin q, (∀ x y, Chain L f x y → rho x y ≤ D) ∧
    ∀ x : Point k, ∀ u : Point k, f (fun j ↦ x j + P * u j) = f x

theorem Periodic.colored {L q D P} (ok : Periodic k L q D P) : Colored k L q D := by
  obtain ⟨f,h,_⟩ := ok
  exact ⟨f,h⟩

theorem rho_le {x y : Point k} (j : Fin k) : (x j - y j).natAbs ≤ rho x y :=
  Finset.single_le_sum (f := fun i ↦ (x i - y i).natAbs) (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_univ j)

theorem rho_uniform {x y : Point k} {r : ℕ} (h : ∀ j, (x j - y j).natAbs ≤ r) :
    rho x y ≤ r * k := by
  unfold rho
  simpa [Nat.mul_comm] using Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦ h j)

end Scale
