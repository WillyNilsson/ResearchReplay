module

public import Nilsson.OrbitSum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Conditional positive-proportion transfer from the orbit estimate
to the final conclusion of thm:shabase. -/

@[expose] public section
noncomputable section
namespace Nilsson.ShaBase
open Matrix Module Finset
open scoped Classical

variable {P X Y J : Type*} [Fintype P]
  {k ι : P → Type*} [∀ p, Field (k p)] [∀ p, Fintype (ι p)] [∀ p, DecidableEq (ι p)]
  [∀ p, Finite (k p)]
  (odd : ∀ p, (2 : k p) ≠ 0) (three : ∀ p, (3 : k p) ≠ 0)
  (size : ∀ p, Fintype.card (ι p) = 4)
  {V : X → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module F (V x)]
  [Fintype J] {O : J → Type*} [∀ j, Finite (O j)] [Finite X] [∀ x, Finite (V x)]
  (A : ∀ _j : J, ∀ p : P, Matrix (ι p) (ι p) (k p))
  (D : ∀ j, O j → ∀ p : P, Matrix (ι p) (ι p) (k p))
  (sym : ∀ j p, (A j p).IsSymm) (nz : ∀ j p, (A j p).det ≠ 0)
  (sq : ∀ j p, IsSquare (A j p).det)
  (H L C δ c : ℚ) (hH : 0 ≤ H) (hC : 0 ≤ C) (hδ : 0 ≤ δ)
  (leading : (Fintype.card J : ℚ) ≤ L*H)
  (orbit : ∀ j, (Nat.card {o // Passes A D j o} : ℚ) ≤
    H^4 * (C * Bit.matrixMass (A j) + δ))
  (lower : c * H^5 * Bit.shortMass k ≤ (Nat.card X : ℚ))
  (source : ∀ j, O j → X) (bit : ∀ x, P → V x → V x → F)
  (cover : Covers A D source bit)
  [Finite Y]
  (B : ∀ x, (P → F) → Pairing (V x))
  (law : ∀ x, BitLaw (B x) (bit x)) (alt : ∀ x u, Alt (B x u))
  (data : ∀ x u, Minimal (B x u) → Data (B x u))
  (f : X → (P → F) → Y) (inj : ∀ u, Function.Injective fun x => f x u)
  (Q : Y → Prop) (transfer : ∀ x u h, (data x u h).Outcome → Q (f x u))

include odd three size sym nz sq hC hδ leading orbit lower cover law alt inj transfer

theorem orbit_transfer :
    H^5 * ((c - L*C*(1/2)^Fintype.card P) * Bit.shortMass k - L*δ) ≤
      3 * (Nat.card {y // Q y} : ℚ) := by
  have h := orbit_twists A D source bit cover B law alt data f inj Q transfer
  have ht : (Nat.card X : ℚ) ≤ 3 * (Nat.card {y // Q y} : ℚ) +
      ∑ j : J, (Nat.card {o // Passes A D j o} : ℚ) := by exact_mod_cast h
  have he := orbit_sum odd three size A D sym nz sq H L C δ hC hδ leading orbit
  linarith only [lower,ht,he]

include hH in
theorem orbit_proportion (many : L*C*(1/2)^Fintype.card P ≤ c/4)
    (tail : L*δ ≤ c/4 * Bit.shortMass k) :
    c/6 * H^5 * Bit.shortMass k ≤ (Nat.card {y // Q y} : ℚ) := by
  have h := orbit_transfer odd three size A D sym nz sq H L C δ c hC hδ leading orbit
    lower source bit cover B law alt data f inj Q transfer
  have hh : c/2 * Bit.shortMass k ≤
      (c - L*C*(1/2)^Fintype.card P) * Bit.shortMass k - L*δ := by
    linarith only [tail,mul_le_mul_of_nonneg_right many (shortMass_pos three).le]
  have he := (mul_le_mul_of_nonneg_left hh (pow_nonneg hH 5)).trans h
  linarith only [he]

end Nilsson.ShaBase
end
