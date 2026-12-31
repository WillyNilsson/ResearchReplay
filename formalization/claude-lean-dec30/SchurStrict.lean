import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import SchurStep
import SchurNull
import SchurDerivative

/-!
# SchurStrict: assembling the strictness statement of Section 2

The weak input is assumed only in the following form. For each `r ≤ d+1` there is a
family `B_r(t) = A_r + t C_r(t)`, where `C_r(t)(x,y)` is continuous at `0` and
`C_r(0) = A_r'(0)`. Whenever `B_r(0)(e,e) > 0`, the inequality
`B_r(t)(v,v) B_r(t)(e,e) ≤ B_r(t)(v,e)^2` holds eventually near `t = 0`.

Two facts are derived here and not assumed:
* `hderiv` comes from `SchurDerivative`.
* `hrad` comes from `SchurNull`, using the inequality at `t = 0`.

Statements:
* `Q_0` has trivial radical.
* `Q_0(x,x) Q_0(H,H) ≤ Q_0(x,H)^2`, with equality iff `x` is a real multiple of `H`.
-/

namespace SchurStrict

open SchurStep

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The weak index inequality at `t = 0`, extracted from the eventual family version. -/
theorem weak_at_zero (Q : ℕ → LinearMap.BilinForm ℝ V) (H : V) (d : ℕ)
    (B : ℕ → ℝ → V × ℝ → V × ℝ → ℝ)
    (hB0 : ∀ r, r ≤ d + 1 → ∀ x y, B r 0 x y = A Q H r x y)
    (hweak : ∀ r, r ≤ d + 1 → ∀ v e, 0 < B r 0 e e →
      ∀ᶠ t in nhds (0:ℝ), B r t v v * B r t e e ≤ B r t v e ^ 2) :
    ∀ r, r ≤ d + 1 → ∀ e : V × ℝ, 0 < A Q H r e e →
      ∀ w, A Q H r w w * A Q H r e e ≤ A Q H r w e ^ 2 := by
  intro r hr e he w
  have he' : 0 < B r 0 e e := by rw [hB0 r hr]; exact he
  have h : B r 0 w w * B r 0 e e ≤ B r 0 w e ^ 2 := (hweak r hr w e he').self_of_nhds
  rw [hB0 r hr, hB0 r hr, hB0 r hr] at h
  exact h

/-- Scope: Section 2 strictness, `d ≥ 1`. The radical of `Q_0` is trivial. The only
weak input is the eventual family inequality; `hderiv` and `hrad` are derived. -/
theorem radical_trivial_strict (Q : ℕ → LinearMap.BilinForm ℝ V) (H : V) (d : ℕ)
    (hd : 1 ≤ d)
    (hsymm : ∀ i x y, Q i x y = Q i y x)
    (hvanish : ∀ i, d < i → ∀ x y, Q i x y = 0)
    (hpos : ∀ i, i ≤ d → 0 < Q i H H)
    (hnondeg : ∀ x, (∀ w, Q d x w = 0) → x = 0)
    (B C : ℕ → ℝ → V × ℝ → V × ℝ → ℝ)
    (hB0 : ∀ r, r ≤ d + 1 → ∀ x y, B r 0 x y = A Q H r x y)
    (hBC : ∀ r, r ≤ d + 1 → ∀ t x y, B r t x y = B r 0 x y + t * C r t x y)
    (hC : ∀ r, r ≤ d + 1 → ∀ x y, ContinuousAt (fun t => C r t x y) 0)
    (hC0 : ∀ r, r ≤ d + 1 → ∀ x y, C r 0 x y = Ad Q H r x y)
    (hweak : ∀ r, r ≤ d + 1 → ∀ v e, 0 < B r 0 e e →
      ∀ᶠ t in nhds (0:ℝ), B r t v v * B r t e e ≤ B r t v e ^ 2)
    (D : V) (hD : ∀ w, Q 0 D w = 0) : D = 0 :=
  SchurDerivative.radical_trivial_of_families Q H d hd hsymm hvanish hpos hnondeg
    B C hB0 hBC hC hC0 hweak
    (SchurNull.hrad_of_weak Q H d hsymm (weak_at_zero Q H d B hB0 hweak)) D hD

/-- Scope: Section 2 strictness, `d ≥ 1`, under the same hypotheses. For every `x`,
`Q_0(x,x) Q_0(H,H) ≤ Q_0(x,H)^2`. Equality holds iff `x = c • H` for some real `c`. -/
theorem hodge_strict (Q : ℕ → LinearMap.BilinForm ℝ V) (H : V) (d : ℕ)
    (hd : 1 ≤ d)
    (hsymm : ∀ i x y, Q i x y = Q i y x)
    (hvanish : ∀ i, d < i → ∀ x y, Q i x y = 0)
    (hpos : ∀ i, i ≤ d → 0 < Q i H H)
    (hnondeg : ∀ x, (∀ w, Q d x w = 0) → x = 0)
    (B C : ℕ → ℝ → V × ℝ → V × ℝ → ℝ)
    (hB0 : ∀ r, r ≤ d + 1 → ∀ x y, B r 0 x y = A Q H r x y)
    (hBC : ∀ r, r ≤ d + 1 → ∀ t x y, B r t x y = B r 0 x y + t * C r t x y)
    (hC : ∀ r, r ≤ d + 1 → ∀ x y, ContinuousAt (fun t => C r t x y) 0)
    (hC0 : ∀ r, r ≤ d + 1 → ∀ x y, C r 0 x y = Ad Q H r x y)
    (hweak : ∀ r, r ≤ d + 1 → ∀ v e, 0 < B r 0 e e →
      ∀ᶠ t in nhds (0:ℝ), B r t v v * B r t e e ≤ B r t v e ^ 2)
    (x : V) :
    Q 0 x x * Q 0 H H ≤ Q 0 x H ^ 2 ∧
      (Q 0 x x * Q 0 H H = Q 0 x H ^ 2 ↔ ∃ c : ℝ, x = c • H) := by
  have w0 := weak_at_zero Q H d B hB0 hweak
  have ha0 : 0 < Q 0 H H := hpos 0 (Nat.zero_le _)
  have hHpos : 0 < A Q H 0 (H, 0) (H, 0) := by rw [A_zero]; exact ha0
  have hineq0 := w0 0 (Nat.zero_le _) (H, 0) hHpos
  refine ⟨?_, ?_⟩
  · have h := hineq0 (x, 0)
    rw [A_zero, A_zero, A_zero] at h
    exact h
  · constructor
    · intro heq
      obtain ⟨c, hc⟩ : ∃ c : ℝ, c = Q 0 x H / Q 0 H H := ⟨_, rfl⟩
      have hca : c * Q 0 H H = Q 0 x H := by rw [hc]; field_simp
      have hs := hsymm 0 H x
      have hyH : Q 0 (x - c • H) H = 0 := by
        simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
          smul_eq_mul]
        linear_combination (-1 : ℝ) * hca
      have hyyA : Q 0 (x - c • H) (x - c • H) * Q 0 H H = 0 := by
        simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
          smul_eq_mul]
        linear_combination heq + (c * Q 0 H H - Q 0 x H) * hca + (-(c * Q 0 H H)) * hs
      have hyy : Q 0 (x - c • H) (x - c • H) = 0 :=
        (mul_eq_zero.mp hyyA).resolve_right ha0.ne'
      have hrad := SchurNull.null_perp_radical Q H hsymm 0 (H, 0) hHpos hineq0
        (x - c • H, 0) (by rw [A_zero]; exact hyy) (by rw [A_zero]; exact hyH)
      have hker : ∀ w, Q 0 (x - c • H) w = 0 := by
        intro w
        have h := hrad (w, 0)
        rw [A_zero] at h
        exact h
      have hy0 := radical_trivial_strict Q H d hd hsymm hvanish hpos hnondeg B C
        hB0 hBC hC hC0 hweak _ hker
      exact ⟨c, sub_eq_zero.mp hy0⟩
    · rintro ⟨c, rfl⟩
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      ring

end SchurStrict

#print axioms SchurStrict.radical_trivial_strict
#print axioms SchurStrict.hodge_strict
