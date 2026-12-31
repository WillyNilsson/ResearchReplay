import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import SchurStep

/-!
# SchurNull: the null-perpendicular input `hrad` from the weak index inequality

This file works with the block forms `SchurStep.A Q H r`, and every index `r` is
allowed, including `r = 0`. We prove symmetry of these forms and linearity in each
slot directly from the definitions. Symmetry needs `Q i` to be symmetric.

Main result: suppose `A_r(e,e) > 0`, and `A_r(w,w) A_r(e,e) ≤ A_r(w,e)^2` holds for
all `w`. Then every `v` with `A_r(v,v) = 0` and `A_r(v,e) = 0` lies in the radical
of `A_r`.

The proof expands the inequality at `w + t • v`. This gives
`(A(w,w) + 2 t A(v,w)) A(e,e) ≤ A(w,e)^2` for all real `t`. If `A(v,w) ≠ 0`, an
explicit choice of `t` contradicts this inequality.
-/

namespace SchurNull

open SchurStep

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

lemma A_symm (Q : ℕ → LinearMap.BilinForm ℝ V) (H : V)
    (hsymm : ∀ i x y, Q i x y = Q i y x) (r : ℕ) (x y : V × ℝ) :
    A Q H r x y = A Q H r y x := by
  rcases r with _ | _ | r
  · show A Q H 0 x y = A Q H 0 y x
    rw [A_zero, A_zero]; exact hsymm 0 x.1 y.1
  · show A Q H 1 x y = A Q H 1 y x
    rw [A_one, A_one]
    linear_combination hsymm 1 x.1 y.1 + y.2 * hsymm 0 x.1 H + x.2 * hsymm 0 H y.1
  · show A Q H (r + 2) x y = A Q H (r + 2) y x
    rw [A_add_two, A_add_two]
    linear_combination hsymm (r + 2) x.1 y.1 + y.2 * hsymm (r + 1) x.1 H
      + x.2 * hsymm (r + 1) H y.1

lemma A_lin_left (Q : ℕ → LinearMap.BilinForm ℝ V) (H : V) (r : ℕ)
    (x x' y : V × ℝ) (t : ℝ) :
    A Q H r (x + t • x') y = A Q H r x y + t * A Q H r x' y := by
  rcases r with _ | _ | r
  · show A Q H 0 (x + t • x') y = A Q H 0 x y + t * A Q H 0 x' y
    rw [A_zero, A_zero, A_zero]
    simp only [Prod.fst_add, Prod.smul_fst, map_add, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply, smul_eq_mul]
  · show A Q H 1 (x + t • x') y = A Q H 1 x y + t * A Q H 1 x' y
    rw [A_one, A_one, A_one]
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, map_add,
      map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] <;> ring
  · show A Q H (r + 2) (x + t • x') y = A Q H (r + 2) x y + t * A Q H (r + 2) x' y
    rw [A_add_two, A_add_two, A_add_two]
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, map_add,
      map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] <;> ring

lemma A_lin_right (Q : ℕ → LinearMap.BilinForm ℝ V) (H : V)
    (hsymm : ∀ i x y, Q i x y = Q i y x) (r : ℕ) (y x x' : V × ℝ) (t : ℝ) :
    A Q H r y (x + t • x') = A Q H r y x + t * A Q H r y x' := by
  rw [A_symm Q H hsymm, A_lin_left, A_symm Q H hsymm r x y, A_symm Q H hsymm r x' y]

/-- Scope: any index `r` (including `r = 0`). For symmetric `Q`, if `A_r(e,e) > 0` and
the weak index inequality `A_r(w,w) A_r(e,e) ≤ A_r(w,e)^2` holds for all `w`, then
every null vector `v` perpendicular to `e` lies in the radical of `A_r`. -/
theorem null_perp_radical (Q : ℕ → LinearMap.BilinForm ℝ V) (H : V)
    (hsymm : ∀ i x y, Q i x y = Q i y x) (r : ℕ) (e : V × ℝ)
    (he : 0 < A Q H r e e)
    (hineq : ∀ w, A Q H r w w * A Q H r e e ≤ A Q H r w e ^ 2)
    (v : V × ℝ) (hvv : A Q H r v v = 0) (hve : A Q H r v e = 0) :
    ∀ w, A Q H r v w = 0 := by
  intro w
  by_contra hb
  have hab : 2 * A Q H r e e * A Q H r v w ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero he.ne') hb
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t * (2 * A Q H r e e * A Q H r v w)
      = A Q H r w e ^ 2 - A Q H r w w * A Q H r e e + 1 :=
    ⟨_, div_mul_cancel₀ _ hab⟩
  have E1 : A Q H r (w + t • v) (w + t • v)
      = A Q H r w w + 2 * t * A Q H r v w + t ^ 2 * A Q H r v v := by
    rw [A_lin_left, A_lin_right Q H hsymm, A_lin_right Q H hsymm,
      A_symm Q H hsymm r w v]
    ring
  have E2 : A Q H r (w + t • v) e = A Q H r w e + t * A Q H r v e :=
    A_lin_left Q H r w v e t
  have h1 := hineq (w + t • v)
  rw [E1, E2, hvv, hve] at h1
  have q1 : (A Q H r w w + 2 * t * A Q H r v w + t ^ 2 * 0) * A Q H r e e
      = A Q H r w w * A Q H r e e + t * (2 * A Q H r e e * A Q H r v w) := by ring
  have q2 : (A Q H r w e + t * 0) ^ 2 = A Q H r w e ^ 2 := by ring
  rw [q1, q2, ht] at h1
  linarith

/-- Scope: Section 2 hypothesis `hrad` of `SchurStep.radical_trivial`. It is derived
from the weak index inequality for every `r ≤ d+1` that has a positive vector. -/
theorem hrad_of_weak (Q : ℕ → LinearMap.BilinForm ℝ V) (H : V) (d : ℕ)
    (hsymm : ∀ i x y, Q i x y = Q i y x)
    (hweak : ∀ r, r ≤ d + 1 → ∀ e : V × ℝ, 0 < A Q H r e e →
      ∀ w, A Q H r w w * A Q H r e e ≤ A Q H r w e ^ 2) :
    ∀ r, 1 ≤ r → r ≤ d + 1 → ∀ v e : V × ℝ,
      0 < A Q H r e e → A Q H r v v = 0 → A Q H r v e = 0 → ∀ w, A Q H r v w = 0 :=
  fun r _ hr v e he hvv hve =>
    null_perp_radical Q H hsymm r e he (hweak r hr e he) v hvv hve

/-- Scope: strictness (Section 2, `d ≥ 1`). This is `SchurStep.radical_trivial` with
`hrad` replaced by the weak index inequality. `hderiv` is still assumed. -/
theorem radical_trivial_of_weak (Q : ℕ → LinearMap.BilinForm ℝ V) (H : V) (d : ℕ)
    (hd : 1 ≤ d)
    (hsymm : ∀ i x y, Q i x y = Q i y x)
    (hvanish : ∀ i, d < i → ∀ x y, Q i x y = 0)
    (hpos : ∀ i, i ≤ d → 0 < Q i H H)
    (hnondeg : ∀ x, (∀ w, Q d x w = 0) → x = 0)
    (hderiv : ∀ r, r ≤ d + 1 → ∀ v e : V × ℝ,
      (∀ w, A Q H r v w = 0) → 0 < A Q H r e e → Ad Q H r v v = 0)
    (hweak : ∀ r, r ≤ d + 1 → ∀ e : V × ℝ, 0 < A Q H r e e →
      ∀ w, A Q H r w w * A Q H r e e ≤ A Q H r w e ^ 2)
    (D : V) (hD : ∀ w, Q 0 D w = 0) : D = 0 :=
  radical_trivial Q H d hd hsymm hvanish hpos hnondeg hderiv
    (hrad_of_weak Q H d hsymm hweak) D hD

end SchurNull

#print axioms SchurNull.null_perp_radical
#print axioms SchurNull.hrad_of_weak
#print axioms SchurNull.radical_trivial_of_weak
