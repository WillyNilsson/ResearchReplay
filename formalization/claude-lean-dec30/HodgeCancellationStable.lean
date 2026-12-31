import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import HodgeRationalTurn
import HodgeConeToEdges
import HodgePositiveSolve

namespace HodgeCancellationStable

open Filter Topology
open HodgeRationalTurn HodgeConeToEdges HodgePositiveSolve

-- Scope: for rationals c, D, E > 0 and a natural p > 0 there is a fixed tail list T
-- (length ≥ 2) of strictly positive rational pairs with tail product V (of the F-images
-- under cmul), such that the columns C+ = (D,-E)*V and C- = (D,E)*V are ℚ-independent
-- (nonzero 2×2 determinant), and for EVERY triple X, Y, Z : ℚ → ℚ² continuous at 0
-- with X 0 = C+, Y 0 = C-, Z 0 = (1,0), and every rational ε > 0, there are n and
-- x, y > 0 with 0 < t = 1/(p n + 1) < ε and x X(t) + y Y(t) + Z(t) = (0,0).
-- The initial positive solution comes from the product-(-1) list of cone_to_edges, and
-- invertibility from columns_det_ne_zero; nothing is assumed.
theorem robust_cancellation (c D E : ℚ) (hc : 0 < c) (hD : 0 < D) (hE : 0 < E)
    (p : ℕ) (hp : 0 < p) :
    ∃ T : List (ℚ × ℚ), 2 ≤ T.length ∧ (∀ q ∈ T, 0 < q.1 ∧ 0 < q.2) ∧
      ∃ V : ℚ × ℚ, V = cprod c (T.map (F D E)) ∧
        qdet (cmul c (D, -E) V) (cmul c (D, E) V) ≠ 0 ∧
        ∀ X Y Z : ℚ → ℚ × ℚ, ContinuousAt X 0 → ContinuousAt Y 0 → ContinuousAt Z 0 →
          X 0 = cmul c (D, -E) V → Y 0 = cmul c (D, E) V → Z 0 = (1, 0) →
          ∀ ε : ℚ, 0 < ε → ∃ n : ℕ, ∃ x y : ℚ, 0 < x ∧ 0 < y ∧
            0 < (1:ℚ) / (p * n + 1) ∧ (1:ℚ) / (p * n + 1) < ε ∧
            x • X (1 / (p * n + 1)) + y • Y (1 / (p * n + 1)) + Z (1 / (p * n + 1))
              = (0, 0) := by
  obtain ⟨_, _, L0, _, _, L, _, hlen, hpos, _, hprod, p0, T, hLT, hV⟩ :=
    cone_to_edges c D E hc hD hE
  subst hLT
  have hlenT : 2 ≤ T.length := by
    simp only [List.length_cons] at hlen
    omega
  have hp0 : 0 < p0.1 ∧ 0 < p0.2 := hpos p0 (by simp)
  have h3 : cmul c (F D E p0) (cprod c (T.map (F D E))) = (-1, 0) := hprod
  generalize hVdef : cprod c (T.map (F D E)) = V at h3 hV
  have hxy : V.1 ≠ 0 ∨ V.2 ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact hV (Prod.ext hcon.1 hcon.2)
  have hind : qdet (cmul c (D, -E) V) (cmul c (D, E) V) ≠ 0 := by
    have h := columns_det_ne_zero D E c V.1 V.2 hD hE hc hxy
    intro h0
    apply h
    simp only [qdet, qmul, cmul] at h0 ⊢
    linear_combination h0
  have h1 := congrArg Prod.fst h3
  have h2 := congrArg Prod.snd h3
  simp only [cmul, F] at h1 h2
  refine ⟨T, hlenT, fun q hq => hpos q (by simp [hq]), V, hVdef.symm, hind, ?_⟩
  intro X Y Z hX hY hZ hX0 hY0 hZ0 ε hε
  have hdet : (X 0).1 * (Y 0).2 - (Y 0).1 * (X 0).2 ≠ 0 := by
    intro h0
    apply hind
    rw [hX0, hY0] at h0
    simp only [qdet]
    linear_combination h0
  have heq1 : (X 0).1 * p0.1 + (Y 0).1 * p0.2 = -(Z 0).1 := by
    rw [hX0, hY0, hZ0]
    simp only [cmul]
    linear_combination h1
  have heq2 : (X 0).2 * p0.1 + (Y 0).2 * p0.2 = -(Z 0).2 := by
    rw [hX0, hY0, hZ0]
    simp only [cmul]
    linear_combination h2
  have hev : ∀ᶠ t in 𝓝 (0:ℚ), ∃ x y : ℚ, 0 < x ∧ 0 < y ∧
      (X t).1 * x + (Y t).1 * y = -(Z t).1 ∧ (X t).2 * x + (Y t).2 * y = -(Z t).2 :=
    positive_perturbation (fun t => (X t).1) (fun t => (Y t).1) (fun t => (X t).2)
      (fun t => (Y t).2) (fun t => -(Z t).1) (fun t => -(Z t).2)
      hX.fst hY.fst hX.snd hY.snd hZ.fst.neg hZ.snd.neg hdet p0.1 p0.2 hp0.1 hp0.2
      heq1 heq2
  obtain ⟨n, hn, ⟨x, y, hx, hy, e1, e2⟩, hlt⟩ :=
    exists_inv_form (hev.and (eventually_lt_nhds hε)) p hp
  refine ⟨n, x, y, hx, hy, hn, hlt, ?_⟩
  have e1' : (X (1 / ((p:ℚ) * n + 1))).1 * x + (Y (1 / ((p:ℚ) * n + 1))).1 * y
      = -(Z (1 / ((p:ℚ) * n + 1))).1 := e1
  have e2' : (X (1 / ((p:ℚ) * n + 1))).2 * x + (Y (1 / ((p:ℚ) * n + 1))).2 * y
      = -(Z (1 / ((p:ℚ) * n + 1))).2 := e2
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    linear_combination e1'
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    linear_combination e2'

end HodgeCancellationStable

#print axioms HodgeCancellationStable.robust_cancellation
