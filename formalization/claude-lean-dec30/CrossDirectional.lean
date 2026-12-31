import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# CrossDirectional

The finite-dimensional part of the directional trace argument (SharpCrossing.tex,
"Two directional bounds"), stated for an arbitrary real inner product space `E`.

Inputs that are delimited as explicit hypotheses (not proved here):

* **Metric differentiation input**: for a direction `j`, the two differential identities
  `-F_jj = 2 ⟪U_j, ē_j⟫` (differentiating `F_j`) and `2 ‖ē_j‖² ≤ -F_jj`
  (from the Lipschitz estimate `(eq:lip)` with `r' = r + ε e_j`).
* **Side-length input**: `‖u_i - u_j‖ ≤ d(Y_i, Y_j)`, given as hypotheses
  `‖u_i - u_j‖ ≤ d_ij` on real numbers `d_ij`.
* **Width input**: the Gaussian width `W` of a 4-point list is modelled as an abstract
  function `W : (Fin 4 → E) → ℝ` satisfying
  (i) midpoint convexity in the list,
  (ii) invariance under the reflection/permutation `(a,b,c,d) ↦ (-c,-d,-a,-b)`,
  (iii) the Gaussian evaluation `W(-a-b, a-b, a+b, -a+b) = 2‖a‖ + 2‖b‖`,
  together with the width bound `W(u_0,u_1,u_2,u_3) ≤ D`.
  The Gaussian expectation itself is outside the scope of this file.
-/

namespace CrossDirectional

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `U_s = (1/4)(-u₀ + u₁ + u₂ - u₃)`. -/
noncomputable def Us (u0 u1 u2 u3 : E) : E := (1/4 : ℝ) • (-u0 + u1 + u2 - u3)

/-- `U_t = (1/4)(-u₀ - u₁ + u₂ + u₃)`. -/
noncomputable def Ut (u0 u1 u2 u3 : E) : E := (1/4 : ℝ) • (-u0 - u1 + u2 + u3)

theorem four_Us (u0 u1 u2 u3 : E) :
    (4 : ℝ) • Us u0 u1 u2 u3 = -u0 + u1 + u2 - u3 := by
  unfold Us
  rw [smul_smul]
  norm_num

theorem four_Ut (u0 u1 u2 u3 : E) :
    (4 : ℝ) • Ut u0 u1 u2 u3 = -u0 - u1 + u2 + u3 := by
  unfold Ut
  rw [smul_smul]
  norm_num

theorem quarter_double (x : E) : (1/4 : ℝ) • (x + x) = (1/2 : ℝ) • x := by
  rw [← two_smul ℝ x, smul_smul]
  norm_num

/-! ### Directional bound (including degenerate directions `ē = 0`) -/

/-- Scope: from the two differential identities `-F = 2⟪U, ē⟫` and `2‖ē‖² ≤ -F`
we get `√(-2F) ≤ 2‖U‖`; no nondegeneracy assumption on `ē` is needed. -/
theorem directional_bound (U e : E) (F : ℝ)
    (hid : -F = 2 * @inner ℝ E _ U e) (hlip : 2 * ‖e‖ ^ 2 ≤ -F) :
    Real.sqrt (-2 * F) ≤ 2 * ‖U‖ := by
  have hcs : @inner ℝ E _ U e ≤ ‖U‖ * ‖e‖ := real_inner_le_norm U e
  have hU := norm_nonneg U
  have he := norm_nonneg e
  have ha : ‖e‖ ≤ ‖U‖ := by
    by_contra h
    have h' : ‖U‖ < ‖e‖ := not_le.mp h
    have hpos : 0 < ‖e‖ := lt_of_le_of_lt hU h'
    have hm := mul_lt_mul_of_pos_right h' hpos
    nlinarith
  have hb : ‖U‖ * ‖e‖ ≤ ‖U‖ * ‖U‖ := mul_le_mul_of_nonneg_left ha hU
  have hle : -2 * F ≤ (2 * ‖U‖) ^ 2 := by nlinarith
  calc Real.sqrt (-2 * F) ≤ Real.sqrt ((2 * ‖U‖) ^ 2) := Real.sqrt_le_sqrt hle
    _ = 2 * ‖U‖ := Real.sqrt_sq (by linarith)

/-! ### Opposite-point symmetrization identities -/

theorem avg0 (u0 u1 u2 u3 : E) :
    (1/2 : ℝ) • (u0 + -u2) = -Us u0 u1 u2 u3 - Ut u0 u1 u2 u3 := by
  calc (1/2 : ℝ) • (u0 + -u2) = (1/4 : ℝ) • ((u0 + -u2) + (u0 + -u2)) :=
        (quarter_double _).symm
    _ = (1/4 : ℝ) • (-(-u0 + u1 + u2 - u3) - (-u0 - u1 + u2 + u3)) := by
        congr 1; abel
    _ = -((1/4 : ℝ) • (-u0 + u1 + u2 - u3)) - (1/4 : ℝ) • (-u0 - u1 + u2 + u3) := by
        rw [smul_sub (1/4 : ℝ) (-(-u0 + u1 + u2 - u3)) (-u0 - u1 + u2 + u3), smul_neg]
    _ = -Us u0 u1 u2 u3 - Ut u0 u1 u2 u3 := rfl

theorem avg1 (u0 u1 u2 u3 : E) :
    (1/2 : ℝ) • (u1 + -u3) = Us u0 u1 u2 u3 - Ut u0 u1 u2 u3 := by
  calc (1/2 : ℝ) • (u1 + -u3) = (1/4 : ℝ) • ((u1 + -u3) + (u1 + -u3)) :=
        (quarter_double _).symm
    _ = (1/4 : ℝ) • ((-u0 + u1 + u2 - u3) - (-u0 - u1 + u2 + u3)) := by
        congr 1; abel
    _ = (1/4 : ℝ) • (-u0 + u1 + u2 - u3) - (1/4 : ℝ) • (-u0 - u1 + u2 + u3) :=
        smul_sub _ _ _
    _ = Us u0 u1 u2 u3 - Ut u0 u1 u2 u3 := rfl

theorem avg2 (u0 u1 u2 u3 : E) :
    (1/2 : ℝ) • (u2 + -u0) = Us u0 u1 u2 u3 + Ut u0 u1 u2 u3 := by
  calc (1/2 : ℝ) • (u2 + -u0) = (1/4 : ℝ) • ((u2 + -u0) + (u2 + -u0)) :=
        (quarter_double _).symm
    _ = (1/4 : ℝ) • ((-u0 + u1 + u2 - u3) + (-u0 - u1 + u2 + u3)) := by
        congr 1; abel
    _ = (1/4 : ℝ) • (-u0 + u1 + u2 - u3) + (1/4 : ℝ) • (-u0 - u1 + u2 + u3) :=
        smul_add _ _ _
    _ = Us u0 u1 u2 u3 + Ut u0 u1 u2 u3 := rfl

theorem avg3 (u0 u1 u2 u3 : E) :
    (1/2 : ℝ) • (u3 + -u1) = -Us u0 u1 u2 u3 + Ut u0 u1 u2 u3 := by
  calc (1/2 : ℝ) • (u3 + -u1) = (1/4 : ℝ) • ((u3 + -u1) + (u3 + -u1)) :=
        (quarter_double _).symm
    _ = (1/4 : ℝ) • (-(-u0 + u1 + u2 - u3) + (-u0 - u1 + u2 + u3)) := by
        congr 1; abel
    _ = -((1/4 : ℝ) • (-u0 + u1 + u2 - u3)) + (1/4 : ℝ) • (-u0 - u1 + u2 + u3) := by
        rw [smul_add (1/4 : ℝ) (-(-u0 + u1 + u2 - u3)) (-u0 - u1 + u2 + u3), smul_neg]
    _ = -Us u0 u1 u2 u3 + Ut u0 u1 u2 u3 := rfl

/-! ### Side bounds via the triangle inequality -/

/-- Scope: `2‖U_s‖ ≤ h/2` with `h = d₀₁ + d₂₃`, given `‖u₀-u₁‖ ≤ d₀₁`, `‖u₂-u₃‖ ≤ d₂₃`. -/
theorem side_bound_s (u0 u1 u2 u3 : E) (d01 d23 : ℝ)
    (h01 : ‖u0 - u1‖ ≤ d01) (h23 : ‖u2 - u3‖ ≤ d23) :
    2 * ‖Us u0 u1 u2 u3‖ ≤ (d01 + d23) / 2 := by
  have hS : -u0 + u1 + u2 - u3 = (u1 - u0) + (u2 - u3) := by abel
  have hn : ‖Us u0 u1 u2 u3‖ = (1/4) * ‖(u1 - u0) + (u2 - u3)‖ := by
    unfold Us
    rw [hS, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 1/4)]
  have htri := norm_add_le (u1 - u0) (u2 - u3)
  rw [norm_sub_rev u1 u0] at htri
  rw [hn]
  linarith

/-- Scope: `2‖U_t‖ ≤ v/2` with `v = d₁₂ + d₀₃`, given `‖u₁-u₂‖ ≤ d₁₂`, `‖u₀-u₃‖ ≤ d₀₃`. -/
theorem side_bound_t (u0 u1 u2 u3 : E) (d12 d03 : ℝ)
    (h12 : ‖u1 - u2‖ ≤ d12) (h03 : ‖u0 - u3‖ ≤ d03) :
    2 * ‖Ut u0 u1 u2 u3‖ ≤ (d12 + d03) / 2 := by
  have hT : -u0 - u1 + u2 + u3 = (u2 - u1) + (u3 - u0) := by abel
  have hn : ‖Ut u0 u1 u2 u3‖ = (1/4) * ‖(u2 - u1) + (u3 - u0)‖ := by
    unfold Ut
    rw [hT, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 1/4)]
  have htri := norm_add_le (u2 - u1) (u3 - u0)
  rw [norm_sub_rev u2 u1, norm_sub_rev u3 u0] at htri
  rw [hn]
  linarith

/-! ### Combined trace inequality -/

/-- Scope: from the metric-differentiation identities in both directions `s,t` and the
abstract width hypotheses (midpoint convexity, reflection/permutation invariance,
Gaussian evaluation on symmetric lists, width bound `≤ D`), we obtain
`√(-2F_ss) + √(-2F_tt) ≤ 2‖U_s‖ + 2‖U_t‖ ≤ D`. -/
theorem combined_trace (u0 u1 u2 u3 es et : E) (Fss Ftt D : ℝ)
    (W : (Fin 4 → E) → ℝ)
    -- metric differentiation input, direction s
    (hid_s : -Fss = 2 * @inner ℝ E _ (Us u0 u1 u2 u3) es) (hlip_s : 2 * ‖es‖ ^ 2 ≤ -Fss)
    -- metric differentiation input, direction t
    (hid_t : -Ftt = 2 * @inner ℝ E _ (Ut u0 u1 u2 u3) et) (hlip_t : 2 * ‖et‖ ^ 2 ≤ -Ftt)
    -- width input
    (hconv : ∀ a b c d a' b' c' d' : E,
      W ![(1/2 : ℝ) • (a + a'), (1/2 : ℝ) • (b + b'), (1/2 : ℝ) • (c + c'),
          (1/2 : ℝ) • (d + d')] ≤ (W ![a, b, c, d] + W ![a', b', c', d']) / 2)
    (hsymm : ∀ a b c d : E, W ![-c, -d, -a, -b] = W ![a, b, c, d])
    (heval : ∀ a b : E, W ![-a - b, a - b, a + b, -a + b] = 2 * ‖a‖ + 2 * ‖b‖)
    (hwidth : W ![u0, u1, u2, u3] ≤ D) :
    Real.sqrt (-2 * Fss) + Real.sqrt (-2 * Ftt)
        ≤ 2 * ‖Us u0 u1 u2 u3‖ + 2 * ‖Ut u0 u1 u2 u3‖ ∧
      2 * ‖Us u0 u1 u2 u3‖ + 2 * ‖Ut u0 u1 u2 u3‖ ≤ D := by
  have hs := directional_bound (Us u0 u1 u2 u3) es Fss hid_s hlip_s
  have ht := directional_bound (Ut u0 u1 u2 u3) et Ftt hid_t hlip_t
  have hc := hconv u0 u1 u2 u3 (-u2) (-u3) (-u0) (-u1)
  rw [avg0 u0 u1 u2 u3, avg1 u0 u1 u2 u3, avg2 u0 u1 u2 u3, avg3 u0 u1 u2 u3,
    heval (Us u0 u1 u2 u3) (Ut u0 u1 u2 u3), hsymm u0 u1 u2 u3] at hc
  constructor
  · linarith
  · linarith

end CrossDirectional

#print axioms CrossDirectional.directional_bound
#print axioms CrossDirectional.side_bound_s
#print axioms CrossDirectional.side_bound_t
#print axioms CrossDirectional.combined_trace
