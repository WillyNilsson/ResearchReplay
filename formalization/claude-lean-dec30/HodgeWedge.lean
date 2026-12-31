import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# HodgeWedge

This file formalizes the algebraic core of Lemma `wedge` and of the completion of
Theorem `main` in `signs.tex`, lines 325–380.

Scope and what is isolated as a hypothesis:

* Formal tensors in `V ⊗ V` are encoded as lists of triples `(c, x, y)`, meaning
  `∑ c • x ⊗ y`.
* The tensor pairing is `q₂(x₁ ⊗ y₁, x₂ ⊗ y₂) = q(x₁,x₂) q(y₁,y₂)`, extended bilinearly.
* The geometric input is the hard Lefschetz / binomial computation
  `((h')^{2e})^{-1} W = binom(2e,e)^{-1} (a ⊠ b - b ⊠ a)`. It is outside this algebraic
  scope. It enters only through the positive rational scaling factor `s`, for example
  `s = 2 * binom(2e,e)^{-1}` up to the bookkeeping factor.
* The sign of Proposition `rational` in even low degree is isolated as an explicit
  hypothesis: every rational value of the scaled wedge self-pairing is nonnegative.
* No rationality of `q(B,B)` is assumed anywhere.
-/

namespace HodgeWedge

variable {K : Type*} [Field K]
variable {V : Type*} [AddCommGroup V] [Module K V]

/-- Formal tensor pairing on lists encoding `∑ c • x ⊗ y`. -/
def tpair (q : LinearMap.BilinForm K V) (s t : List (K × V × V)) : K :=
  (s.map fun u => (t.map fun v => u.1 * v.1 * (q u.2.1 v.2.1 * q u.2.2 v.2.2)).sum).sum

/-- The formal tensor `A ⊗ B - B ⊗ A`. -/
def wedge (A B : V) : List (K × V × V) := [(1, A, B), (-1, B, A)]

/-- Expansion of the tensor pairing of `A ⊗ B - B ⊗ A` with itself. -/
theorem wedge_pair (q : LinearMap.BilinForm K V) (hsym : ∀ x y, q x y = q y x) (A B : V) :
    tpair q (wedge A B) (wedge A B) = 2 * (q A A * q B B - q A B ^ 2) := by
  have h := hsym B A
  simp only [tpair, wedge, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  linear_combination (-2 * q A B) * h

-- Scope: radical step of Lemma `wedge`. Here `q(A,A) = 0` and `q(A,B) = a` is rational.
-- The sign hypothesis says every rational value of the scaled wedge self-pairing is
-- nonnegative. The conclusion is `a = 0`. No rationality of `q(B,B)` is assumed.
theorem radical_step [CharZero K] (q : LinearMap.BilinForm K V)
    (hsym : ∀ x y, q x y = q y x) (A B : V) (a s : ℚ) (hs : 0 < s)
    (hAA : q A A = 0) (hAB : q A B = (a : K))
    (hpos : ∀ r : ℚ, (s : K) * tpair q (wedge A B) (wedge A B) = (r : K) → 0 ≤ r) :
    a = 0 := by
  have h1 : (s : K) * tpair q (wedge A B) (wedge A B) = ((-2 * s * a ^ 2 : ℚ) : K) := by
    rw [wedge_pair q hsym, hAA, hAB]
    push_cast
    ring
  have h2 := hpos _ h1
  have ha2 : a ^ 2 ≤ 0 := by
    by_contra hc
    push_neg at hc
    have := mul_pos hs hc
    linarith
  have h3 : a ^ 2 = 0 := le_antisymm ha2 (sq_nonneg a)
  exact (pow_eq_zero_iff two_ne_zero).mp h3

/-- Specialization with the central binomial scaling `s = 2 * binom(2e,e)^{-1}`. -/
theorem radical_step_binom [CharZero K] (q : LinearMap.BilinForm K V)
    (hsym : ∀ x y, q x y = q y x) (A B : V) (a : ℚ) (e : ℕ)
    (hAA : q A A = 0) (hAB : q A B = (a : K))
    (hpos : ∀ r : ℚ, ((2 * ((Nat.choose (2 * e) e : ℚ))⁻¹ : ℚ) : K) *
        tpair q (wedge A B) (wedge A B) = (r : K) → 0 ≤ r) :
    a = 0 := by
  have hc : (0 : ℚ) < (Nat.choose (2 * e) e : ℚ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hs : (0 : ℚ) < 2 * ((Nat.choose (2 * e) e : ℚ))⁻¹ := by
    have := inv_pos.mpr hc
    linarith
  exact radical_step q hsym A B a _ hs hAA hAB hpos

-- Scope: completion of Theorem `main`. `A = h^e x` has `q(A,A) = 0`. For each
-- complementary class `i`, `B i = D_L b_i` and the intersection `pairX i = ∫ x b_i`
-- equals `q(A, B i)`; this compatibility is a hypothesis encoding the
-- top-coefficient computation. The off-diagonal rationality is explicit
-- (`hrat`), and the high primitive sign test is explicit (`hpos`).
-- Conclusion: `x` pairs to zero with every complementary class.
theorem complement_vanish [CharZero K] (q : LinearMap.BilinForm K V)
    (hsym : ∀ x y, q x y = q y x) {ι : Type*} (pairX : ι → K) (A : V) (B : ι → V)
    (s : ℚ) (hs : 0 < s) (hAA : q A A = 0)
    (hrat : ∀ i, ∃ a : ℚ, q A (B i) = (a : K))
    (hpos : ∀ i, ∀ r : ℚ,
      (s : K) * tpair q (wedge A (B i)) (wedge A (B i)) = (r : K) → 0 ≤ r)
    (hcompat : ∀ i, pairX i = q A (B i)) :
    ∀ i, pairX i = 0 := by
  intro i
  obtain ⟨a, ha⟩ := hrat i
  have h0 := radical_step q hsym A (B i) a s hs hAA ha (hpos i)
  rw [hcompat i, ha, h0]
  simp

end HodgeWedge

#print axioms HodgeWedge.wedge_pair
#print axioms HodgeWedge.radical_step
#print axioms HodgeWedge.radical_step_binom
#print axioms HodgeWedge.complement_vanish
