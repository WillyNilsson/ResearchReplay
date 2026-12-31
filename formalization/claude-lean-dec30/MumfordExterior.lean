-- MumfordExterior: an elementary formalization of the finite character selection in the
-- exterior cube of the conductor-nine surface pencil, as in Lemma `cube` and in the second
-- check via U1 = H^0(K_X(B)).
--
-- Scope and modelling assumptions. These are only the combinatorial component.
-- * The geometry is not formalized. The tables of character multiplicities are taken as
--   input data from the manuscript:
--     dim W_j = dim W_j^{1,0} + dim W_j^{0,1}, and dim (U_1)_j.
-- * The H-condition is modelled by: all indices are congruent mod 3.
-- * The h-condition is modelled by: (a+b+c+27-3a) % 9 = 0. This is the character of
--   h = (σ^{-2}, σ, σ). It is shifted by 27 to avoid truncated subtraction.
-- * The exterior-cube multiplicity of a sorted triple a ≤ b ≤ c is the dimension of the
--   corresponding summand of Λ^3. That is C(m,3) for three equal indices, C(m,2)*m' for
--   two equal indices, and the product for distinct indices.
-- * The "total 16" is stated as the sum of the multiplicities of the two classified
--   survivors. Together with the classification this gives the rank of P. A full nested
--   sum over all 9^3 triples is not formalized.
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

namespace MumfordExterior

/-- Multiplicities of H^1 characters: dim W_j for j = 0..8 (W_0 = 0). -/
def h1Mult : ℕ → ℕ
  | 1 => 2
  | 2 => 2
  | 3 => 1
  | 4 => 2
  | 5 => 2
  | 6 => 1
  | 7 => 2
  | 8 => 2
  | _ => 0

/-- Multiplicities of the meromorphic characters dim (U_1)_j for j = 0..8. -/
def u1Mult : ℕ → ℕ
  | 1 => 2
  | 2 => 2
  | 3 => 2
  | 4 => 1
  | 5 => 1
  | 6 => 1
  | _ => 0

/-- Sorted triple of indices in 0..8 satisfying the H-condition and the h-condition. -/
def admissible (a b c : ℕ) : Prop :=
  a ≤ b ∧ b ≤ c ∧ c ≤ 8 ∧ a % 3 = b % 3 ∧ b % 3 = c % 3 ∧
    (a + b + c + 27 - 3 * a) % 9 = 0

/-- Multiplicity of the sorted triple (a,b,c) in the exterior cube. -/
def extMult (m : ℕ → ℕ) (a b c : ℕ) : ℕ :=
  if a = b ∧ b = c then Nat.choose (m a) 3
  else if a = b then Nat.choose (m a) 2 * m c
  else if b = c then m a * Nat.choose (m b) 2
  else m a * m b * m c

/-- The two survivors are admissible. -/
lemma admissible_147 : admissible 1 4 7 := by
  unfold admissible; decide

lemma admissible_258 : admissible 2 5 8 := by
  unfold admissible; decide

/-- The multiplicity of each H^1 survivor is 8. -/
theorem h1_mult_values : extMult h1Mult 1 4 7 = 8 ∧ extMult h1Mult 2 5 8 = 8 := by
  constructor <;> decide

/-- The total multiplicity of the H^1 survivors is 16. -/
theorem h1_total : extMult h1Mult 1 4 7 + extMult h1Mult 2 5 8 = 16 := by
  decide

-- Scope: for H^1, the admissible sorted triples with nonzero exterior-cube multiplicity
-- are exactly (1,4,7) and (2,5,8).
theorem h1_selection (a b c : ℕ) :
    (admissible a b c ∧ extMult h1Mult a b c ≠ 0) ↔
      ((a = 1 ∧ b = 4 ∧ c = 7) ∨ (a = 2 ∧ b = 5 ∧ c = 8)) := by
  constructor
  · rintro ⟨⟨hab, hbc, hc, h1, h2, h3⟩, hne⟩
    have ha : a ≤ 8 := by omega
    have hb : b ≤ 8 := by omega
    interval_cases a <;> interval_cases b <;> interval_cases c <;>
      first
        | omega
        | exact (hne (by decide)).elim
        | decide
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · exact ⟨admissible_147, by decide⟩
    · exact ⟨admissible_258, by decide⟩

-- Scope: for U_1, there are no survivors. Every admissible sorted triple has exterior-cube
-- multiplicity zero.
theorem u1_no_survivors (a b c : ℕ) (h : admissible a b c) :
    extMult u1Mult a b c = 0 := by
  obtain ⟨hab, hbc, hc, h1, h2, h3⟩ := h
  have ha : a ≤ 8 := by omega
  have hb : b ≤ 8 := by omega
  interval_cases a <;> interval_cases b <;> interval_cases c <;>
    first
      | omega
      | decide

end MumfordExterior

#print axioms MumfordExterior.h1_selection
#print axioms MumfordExterior.h1_mult_values
#print axioms MumfordExterior.h1_total
#print axioms MumfordExterior.u1_no_survivors
