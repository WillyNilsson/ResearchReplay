import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import HodgeRationalTurn

namespace HodgeConeToEdges

open HodgeRationalTurn

/-- The linear map `F(A,B) = (D(A+B), -E(A-B))`, i.e. `D(A+B) - E(A-B) y` in coordinates. -/
def F (D E : ℚ) (p : ℚ × ℚ) : ℚ × ℚ := (D * (p.1 + p.2), -(E * (p.1 - p.2)))

/-- The inverse formulas: `(h,b) ↦ ((h/D - b/E)/2, (h/D + b/E)/2)`. -/
def G (D E : ℚ) (q : ℚ × ℚ) : ℚ × ℚ := ((q.1 / D - q.2 / E) / 2, (q.1 / D + q.2 / E) / 2)

lemma F_G (D E : ℚ) (hD : D ≠ 0) (hE : E ≠ 0) (q : ℚ × ℚ) : F D E (G D E q) = q := by
  refine Prod.ext ?_ ?_
  · show D * ((q.1 / D - q.2 / E) / 2 + (q.1 / D + q.2 / E) / 2) = q.1
    calc _ = q.1 * (D * D⁻¹) := by ring
      _ = q.1 := by rw [mul_inv_cancel₀ hD, mul_one]
  · show -(E * ((q.1 / D - q.2 / E) / 2 - (q.1 / D + q.2 / E) / 2)) = q.2
    calc _ = q.2 * (E * E⁻¹) := by ring
      _ = q.2 := by rw [mul_inv_cancel₀ hE, mul_one]

lemma map_F_G (D E : ℚ) (hD : D ≠ 0) (hE : E ≠ 0) (M : List (ℚ × ℚ)) :
    (M.map (G D E)).map (F D E) = M := by
  induction M with
  | nil => rfl
  | cons q M ih => simp only [List.map_cons, F_G D E hD hE, ih]

lemma G_pos (D E : ℚ) (hD : 0 < D) (hE : 0 < E) (q : ℚ × ℚ)
    (h2 : |q.2| < E / D * q.1) : 0 < (G D E q).1 ∧ 0 < (G D E q).2 := by
  obtain ⟨hl, hr⟩ := abs_lt.mp h2
  have e : (E / D * q.1 - q.2) * E⁻¹ = q.1 / D * (E * E⁻¹) - q.2 / E := by ring
  have e' : (E / D * q.1 + q.2) * E⁻¹ = q.1 / D * (E * E⁻¹) + q.2 / E := by ring
  rw [mul_inv_cancel₀ hE.ne', mul_one] at e e'
  have p1 : 0 < (E / D * q.1 - q.2) * E⁻¹ := mul_pos (by linarith) (inv_pos.mpr hE)
  have p2 : 0 < (E / D * q.1 + q.2) * E⁻¹ := mul_pos (by linarith) (inv_pos.mpr hE)
  refine ⟨?_, ?_⟩
  · show 0 < (q.1 / D - q.2 / E) / 2
    linarith
  · show 0 < (q.1 / D + q.2 / E) / 2
    linarith

-- Scope: for rational c, D, E > 0: the constant pair (1/(2D),1/(2D)) maps to (1,0) under F,
-- every list of such pairs has product (1,0), and there is an explicit list L = L0.map G
-- (L0 from exact_cancellation with h = E/D) of length ≥ 3 with strictly positive rational
-- entries, F∘G = id on it, product (-1,0), and after splitting off the first pair the
-- tail product is nonzero.
theorem cone_to_edges (c D E : ℚ) (hc : 0 < c) (hD : 0 < D) (hE : 0 < E) :
    F D E (1 / (2 * D), 1 / (2 * D)) = (1, 0) ∧
    (∀ M : List (ℚ × ℚ), (∀ q ∈ M, q = (1 / (2 * D), 1 / (2 * D))) →
        cprod c (M.map (F D E)) = (1, 0)) ∧
    ∃ L0 : List (ℚ × ℚ), cprod c L0 = (-1, 0) ∧ (∀ q ∈ L0, 0 < q.1 ∧ |q.2| < E / D * q.1) ∧
      ∃ L : List (ℚ × ℚ), L = L0.map (G D E) ∧ 3 ≤ L.length ∧
        (∀ p ∈ L, 0 < p.1 ∧ 0 < p.2) ∧
        L.map (F D E) = L0 ∧ cprod c (L.map (F D E)) = (-1, 0) ∧
        ∃ p T, L = p :: T ∧ cprod c (T.map (F D E)) ≠ (0, 0) := by
  have hFu : F D E (1 / (2 * D), 1 / (2 * D)) = (1, 0) := by
    refine Prod.ext ?_ ?_
    · show D * (1 / (2 * D) + 1 / (2 * D)) = 1
      calc _ = D * D⁻¹ := by ring
        _ = 1 := mul_inv_cancel₀ hD.ne'
    · show -(E * (1 / (2 * D) - 1 / (2 * D))) = 0
      ring
  have hUnit : ∀ M : List (ℚ × ℚ), (∀ q ∈ M, q = (1 / (2 * D), 1 / (2 * D))) →
      cprod c (M.map (F D E)) = (1, 0) := by
    intro M
    induction M with
    | nil => intro _; rfl
    | cons q M ih =>
      intro h
      have hq : q = (1 / (2 * D), 1 / (2 * D)) := h q (List.mem_cons.mpr (Or.inl rfl))
      have hM := ih (fun r hr => h r (List.mem_cons.mpr (Or.inr hr)))
      show cmul c (F D E q) (cprod c (M.map (F D E))) = (1, 0)
      rw [hM, hq, hFu]
      refine Prod.ext ?_ ?_ <;> simp [cmul]
  obtain ⟨L0, hlen, hcone, hprod⟩ := exact_cancellation c (E / D) hc (div_pos hE hD)
  refine ⟨hFu, hUnit, L0, hprod, hcone, L0.map (G D E), rfl,
    by rw [List.length_map]; exact hlen, ?_, map_F_G D E hD.ne' hE.ne' L0,
    by rw [map_F_G D E hD.ne' hE.ne']; exact hprod, ?_⟩
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact G_pos D E hD hE q (hcone q hq).2
  · cases L0 with
    | nil => simp at hlen
    | cons q T =>
      refine ⟨G D E q, T.map (G D E), rfl, ?_⟩
      intro h0
      rw [map_F_G D E hD.ne' hE.ne'] at h0
      have h3 : cmul c q (cprod c T) = (-1, 0) := hprod
      rw [h0] at h3
      have h4 := congrArg Prod.fst h3
      simp [cmul] at h4

end HodgeConeToEdges

#print axioms HodgeConeToEdges.cone_to_edges
