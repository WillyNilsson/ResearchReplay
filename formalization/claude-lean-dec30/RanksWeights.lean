import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# RanksWeights

Formalization of the explicit weight computations in Sections 10 and 12 of
Willy Nilsson's manuscript (rank321.tex).

* The circulant span test: the vector `(A,0,B)` and its cyclic shifts
  `(B,A,0)`, `(0,B,A)` satisfy no nontrivial rational relation when
  `A^3 + B^3 ≠ 0`. The circulant determinant is `A^3 + B^3`.
* Its application to the Hodge-circle exponents `A = 4 - 2r`, `B = ±2r`,
  for every natural number `r ≥ 2`.
* The consequence for signed slot counts. If the circle weight of a tensor
  with `p_j` positive and `n_j` negative slots at label `j` vanishes, then
  `p_j = n_j` for each label.
* Separately, the eigenvalues `4/3, -2/3, -2/3` of the traceless circle
  derivative in `sl_3` are not permuted into their negatives. So the dual
  automorphism of `sl_3` cannot match them.

The representation-theoretic translation, namely that invariance forces a
vanishing circle weight, is not formalized here. Only the exact arithmetic
content is proved.
-/

namespace RanksWeights

/-- Circulant span test. A rational relation among `(A,0,B)` and its cyclic
shifts is trivial when `A^3 + B^3 ≠ 0`. -/
theorem cyclic_relation_trivial (A B x y z : ℚ) (hAB : A ^ 3 + B ^ 3 ≠ 0)
    (hrel : x • (A, 0, B) + y • (B, A, 0) + z • (0, B, A)
      = ((0 : ℚ), (0 : ℚ), (0 : ℚ))) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq] at hrel
  obtain ⟨e1, e2, e3⟩ := hrel
  have hx : x * (A ^ 3 + B ^ 3) = 0 := by
    linear_combination A ^ 2 * e1 - A * B * e2 + B ^ 2 * e3
  have hy : y * (A ^ 3 + B ^ 3) = 0 := by
    linear_combination A ^ 2 * e2 - A * B * e3 + B ^ 2 * e1
  have hz : z * (A ^ 3 + B ^ 3) = 0 := by
    linear_combination A ^ 2 * e3 - A * B * e1 + B ^ 2 * e2
  refine ⟨?_, ?_, ?_⟩
  · rcases mul_eq_zero.1 hx with h | h
    · exact h
    · exact absurd h hAB
  · rcases mul_eq_zero.1 hy with h | h
    · exact h
    · exact absurd h hAB
  · rcases mul_eq_zero.1 hz with h | h
    · exact h
    · exact absurd h hAB

/-- For `A = 4 - 2r` and `B = ε·2r` with `ε = ±1` and natural `r ≥ 2`,
we have `A^3 + B^3 ≠ 0`. -/
theorem exponent_cube_sum_ne_zero (r : ℕ) (hr : 2 ≤ r) (ε : ℚ)
    (hε : ε = 1 ∨ ε = -1) :
    (4 - 2 * (r : ℚ)) ^ 3 + (ε * (2 * (r : ℚ))) ^ 3 ≠ 0 := by
  have hr' : (2 : ℚ) ≤ r := by exact_mod_cast hr
  rcases hε with rfl | rfl
  · intro h
    have h2 : 48 * ((r : ℚ) - 1) ^ 2 + 16 = 0 := by linear_combination h
    nlinarith [sq_nonneg ((r : ℚ) - 1)]
  · intro h
    have h2 : -16 * (((r : ℚ) - 1) * (((r : ℚ) - 1) ^ 2 + 3)) = 0 := by
      linear_combination h
    have hpos : 0 < ((r : ℚ) - 1) * (((r : ℚ) - 1) ^ 2 + 3) :=
      mul_pos (by linarith) (by nlinarith [sq_nonneg ((r : ℚ) - 1)])
    linarith

/-- Scope: the cyclic shifts of the Hodge-circle exponent vector
`(4-2r, 0, ±2r)` admit only the trivial rational relation, for every
natural `r ≥ 2`. -/
theorem circle_shifts_independent (r : ℕ) (hr : 2 ≤ r) (ε : ℚ)
    (hε : ε = 1 ∨ ε = -1) (x y z : ℚ)
    (hrel : x • (4 - 2 * (r : ℚ), (0 : ℚ), ε * (2 * (r : ℚ)))
      + y • (ε * (2 * (r : ℚ)), 4 - 2 * (r : ℚ), (0 : ℚ))
      + z • ((0 : ℚ), ε * (2 * (r : ℚ)), 4 - 2 * (r : ℚ))
      = ((0 : ℚ), (0 : ℚ), (0 : ℚ))) :
    x = 0 ∧ y = 0 ∧ z = 0 :=
  cyclic_relation_trivial _ _ x y z (exponent_cube_sum_ne_zero r hr ε hε) hrel

/-- Scope: balanced multiplicities. If the signed count differences
`p_j - n_j` give a vanishing circle weight, then at each of the three labels
the numbers of positive and negative slots agree. Here `r ≥ 2` is natural
and `ε = ±1`. -/
theorem balanced_multiplicities (r : ℕ) (hr : 2 ≤ r) (ε : ℚ)
    (hε : ε = 1 ∨ ε = -1) (p0 p1 p2 n0 n1 n2 : ℕ)
    (hw : ((p0 : ℚ) - n0) • (4 - 2 * (r : ℚ), (0 : ℚ), ε * (2 * (r : ℚ)))
      + ((p1 : ℚ) - n1) • (ε * (2 * (r : ℚ)), 4 - 2 * (r : ℚ), (0 : ℚ))
      + ((p2 : ℚ) - n2) • ((0 : ℚ), ε * (2 * (r : ℚ)), 4 - 2 * (r : ℚ))
      = ((0 : ℚ), (0 : ℚ), (0 : ℚ))) :
    p0 = n0 ∧ p1 = n1 ∧ p2 = n2 := by
  obtain ⟨h0, h1, h2⟩ := circle_shifts_independent r hr ε hε _ _ _ hw
  have k0 : (p0 : ℚ) = n0 := sub_eq_zero.1 h0
  have k1 : (p1 : ℚ) = n1 := sub_eq_zero.1 h1
  have k2 : (p2 : ℚ) = n2 := sub_eq_zero.1 h2
  exact ⟨by exact_mod_cast k0, by exact_mod_cast k1, by exact_mod_cast k2⟩

/-- Eigenvalues of the traceless circle derivative in `sl_3`:
`4/3` once and `-2/3` twice. -/
def circleEv (i : Fin 3) : ℚ := if i = 0 then 4 / 3 else -2 / 3

/-- Scope: the two-versus-one spectrum excludes duality for `SL_3`. No
permutation of the eigenvalues `(4/3, -2/3, -2/3)` equals their negation. -/
theorem sl3_no_dual_matching :
    ¬ ∃ σ : Equiv.Perm (Fin 3), ∀ i, circleEv (σ i) = -circleEv i := by
  rintro ⟨σ, h⟩
  have h0 := h 0
  unfold circleEv at h0
  split_ifs at h0 <;> norm_num at h0

end RanksWeights

#print axioms RanksWeights.cyclic_relation_trivial
#print axioms RanksWeights.exponent_cube_sum_ne_zero
#print axioms RanksWeights.circle_shifts_independent
#print axioms RanksWeights.balanced_multiplicities
#print axioms RanksWeights.sl3_no_dual_matching
