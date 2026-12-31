import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# CentreLabels

These definitions encode the four ordered labels of the exceptional sequence
`E_1, …, E_4` from the Beauville-type example:
`(0,0), (-1,0), (0,-1), (-1,-1)`.

They also encode the displayed Ext-dimension formula
`d_ij(a) = (1+2a+x_i-x_j)(1+2a+y_i-y_j) - δ_ij δ_{a0}`.

The Riemann–Roch and purity input that justifies this formula is outside the
scope of this file. We take the displayed formula as the definition of `d`.
-/

namespace CentreLabels

/-- `x`-coordinates of the labels `E_1, …, E_4`. -/
def lx : Fin 4 → ℚ := ![0, -1, 0, -1]

/-- `y`-coordinates of the labels `E_1, …, E_4`. -/
def ly : Fin 4 → ℚ := ![0, 0, -1, -1]

/-- The displayed formula for `d_ij(a)`. The diagonal correction `-1` is
included only when `i = j` and `a = 0`. -/
def d (a : ℕ) (i j : Fin 4) : ℚ :=
  (1 + 2 * (a : ℚ) + lx i - lx j) * (1 + 2 * (a : ℚ) + ly i - ly j)
    - (if i = j ∧ a = 0 then 1 else 0)

/- Scope: the pairing `∑_{i,j} d_ij(a) d_ji(b)` is computed in closed form
for all naturals `a, b` with `a + b > 0`, using the displayed formula for
`d`. -/
theorem pairing_sum (a b : ℕ) (hab : 0 < a + b) :
    (∑ i : Fin 4, ∑ j : Fin 4, d a i j * d b j i)
      = (4 * (1 + 2 * (a : ℚ)) * (1 + 2 * (b : ℚ)) - 2) ^ 2
        - (if a = 0 then 4 * (1 + 2 * (b : ℚ)) ^ 2 else 0)
        - (if b = 0 then 4 * (1 + 2 * (a : ℚ)) ^ 2 else 0) := by
  by_cases ha : a = 0
  · by_cases hb : b = 0
    · omega
    · subst ha
      simp [Fin.sum_univ_four, d, lx, ly, hb]
      all_goals ring
  · by_cases hb : b = 0
    · subst hb
      simp [Fin.sum_univ_four, d, lx, ly, ha]
      all_goals ring
    · simp [Fin.sum_univ_four, d, lx, ly, ha, hb]
      all_goals ring

/- Scope: the diagonal half-turn correction. For even positive `N`, the
self-pairing at gap `N/2` is `4(N+1)^2`, so half of it is `2(N+1)^2`. This
is the amount subtracted for even `N`. We read the manuscript's phrase
"2(N+1)^2 subtracted for even N" as this statement. -/
theorem diagonal_halfturn (N : ℕ) (hN : 0 < N) (he : Even N) :
    (∑ i : Fin 4, d (N / 2) i i) = 4 * ((N : ℚ) + 1) ^ 2 := by
  obtain ⟨k, hk⟩ := he
  subst hk
  have hk0 : k ≠ 0 := by omega
  rw [show (k + k) / 2 = k by omega]
  simp [Fin.sum_univ_four, d, lx, ly, hk0]
  all_goals push_cast
  all_goals ring

/-- The halved form of the diagonal half-turn correction. -/
theorem diagonal_halfturn_half (N : ℕ) (hN : 0 < N) (he : Even N) :
    (1 / 2 : ℚ) * (∑ i : Fin 4, d (N / 2) i i) = 2 * ((N : ℚ) + 1) ^ 2 := by
  rw [diagonal_halfturn N hN he]
  ring

/- Scope: the displayed square identity for the centre dimension, stated
for all rational `m`. -/
theorem centre_square (m : ℚ) :
    12 * (2 * m - 1) * (2 * m) + 9 * (2 * m - 1) ^ 2 + 4 * (2 * m) ^ 2
      = (10 * m - 3) ^ 2 := by
  ring

end CentreLabels

#print axioms CentreLabels.pairing_sum
#print axioms CentreLabels.diagonal_halfturn
#print axioms CentreLabels.diagonal_halfturn_half
#print axioms CentreLabels.centre_square
