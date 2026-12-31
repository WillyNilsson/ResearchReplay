import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# SchurStep: the finite recurrence of Section 2

We work on `V × ℝ`, where the second coordinate is the `z`-direction. The forms are
`Q : ℕ → BilinForm ℝ V`, assumed symmetric, with `Q i = 0` for `i > d`.

* `A Q H r` is the block form `A_r = A_r(0)`.
  It is `Q 0` on `V` for `r = 0`, with no `z`-coordinate used.
  For `r = 1` the `zz`-entry is `Q_{-1}(H,H) = 0`.
* `Ad Q H r` is the derivative `A_r'(0)`.
  It is obtained entrywise from `Q_i'(0) = (i+1) Q_{i+1}`.
  This gives the factors `r+1, r, r-1` on the entries `Q_r, Q_{r-1}, Q_{r-2}`.

The two general inputs of Section 2 are isolated as hypotheses (`hderiv`, `hrad`).
Both are consequences of the weak input of Sections 3–7: at most one positive
eigenvalue for `A_r(t)`.

* `hderiv`: zero derivative on the radical. If `v ∈ ker A_r` and `A_r` has a
  positive vector, then `A_r'(0)(v,v) = 0`.
* `hrad`: a null vector perpendicular to a positive vector lies in the radical.
  This is required for `1 ≤ r ≤ d+1`.

The transition `ker A_r → ker A_{r+1}` is NOT assumed. It is proved by the algebra
with the factors `r-1, r, r+1`.
-/

namespace SchurStep

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The block forms `A_r` on `V × ℝ` (second coordinate = `z`). -/
def A (Q : ℕ → LinearMap.BilinForm ℝ V) (H : V) : ℕ → V × ℝ → V × ℝ → ℝ
  | 0, x, y => Q 0 x.1 y.1
  | 1, x, y => Q 1 x.1 y.1 + y.2 * Q 0 x.1 H + x.2 * Q 0 H y.1
  | r + 2, x, y => Q (r + 2) x.1 y.1 + y.2 * Q (r + 1) x.1 H
      + x.2 * Q (r + 1) H y.1 + x.2 * y.2 * Q r H H

/-- The derivative `A_r'(0)`, computed entrywise from `Q_i'(0) = (i+1) Q_{i+1}`.
For index `r+1` the factors are `(r+1)+1`, `r+1`, `r`. -/
def Ad (Q : ℕ → LinearMap.BilinForm ℝ V) (H : V) : ℕ → V × ℝ → V × ℝ → ℝ
  | 0, x, y => Q 1 x.1 y.1
  | r + 1, x, y => ((r : ℝ) + 2) * Q (r + 2) x.1 y.1
      + ((r : ℝ) + 1) * (y.2 * Q (r + 1) x.1 H + x.2 * Q (r + 1) H y.1)
      + (r : ℝ) * x.2 * y.2 * Q r H H

lemma A_zero (Q : ℕ → LinearMap.BilinForm ℝ V) (H : V) (x y : V × ℝ) :
    A Q H 0 x y = Q 0 x.1 y.1 := rfl

lemma A_one (Q : ℕ → LinearMap.BilinForm ℝ V) (H : V) (x y : V × ℝ) :
    A Q H 1 x y = Q 1 x.1 y.1 + y.2 * Q 0 x.1 H + x.2 * Q 0 H y.1 := rfl

lemma A_add_two (Q : ℕ → LinearMap.BilinForm ℝ V) (H : V) (r : ℕ) (x y : V × ℝ) :
    A Q H (r + 2) x y = Q (r + 2) x.1 y.1 + y.2 * Q (r + 1) x.1 H
      + x.2 * Q (r + 1) H y.1 + x.2 * y.2 * Q r H H := rfl

lemma Ad_zero (Q : ℕ → LinearMap.BilinForm ℝ V) (H : V) (x y : V × ℝ) :
    Ad Q H 0 x y = Q 1 x.1 y.1 := rfl

lemma Ad_succ (Q : ℕ → LinearMap.BilinForm ℝ V) (H : V) (r : ℕ) (x y : V × ℝ) :
    Ad Q H (r + 1) x y = ((r : ℝ) + 2) * Q (r + 2) x.1 y.1
      + ((r : ℝ) + 1) * (y.2 * Q (r + 1) x.1 H + x.2 * Q (r + 1) H y.1)
      + (r : ℝ) * x.2 * y.2 * Q r H H := rfl

lemma A_succ_pair (Q : ℕ → LinearMap.BilinForm ℝ V) (H : V) (s : ℕ) (x : V × ℝ) (y : V) :
    A Q H (s + 1) x (y, 0) = Q (s + 1) x.1 y + x.2 * Q s H y := by
  rcases s with _ | t
  · show A Q H 1 x (y, 0) = Q 1 x.1 y + x.2 * Q 0 H y
    rw [A_one]; simp
  · show A Q H (t + 2) x (y, 0) = Q (t + 2) x.1 y + x.2 * Q (t + 1) H y
    rw [A_add_two]; simp

/-- Scope: Section 2 recurrence.
Let `D ∈ ker Q_0`, `d ≥ 1`, and `a_i > 0` for `i ≤ d`. Assume the two general inputs
`hderiv` and `hrad`. Put `c = Q_1(D,H)/a_0`. Then `v = D - c z` lies in `ker A_r` for
all `1 ≤ r ≤ d+1`. -/
theorem kernel_chain (Q : ℕ → LinearMap.BilinForm ℝ V) (H : V) (d : ℕ) (hd : 1 ≤ d)
    (hsymm : ∀ i x y, Q i x y = Q i y x)
    (hvanish : ∀ i, d < i → ∀ x y, Q i x y = 0)
    (hpos : ∀ i, i ≤ d → 0 < Q i H H)
    (hderiv : ∀ r, r ≤ d + 1 → ∀ v e : V × ℝ,
      (∀ w, A Q H r v w = 0) → 0 < A Q H r e e → Ad Q H r v v = 0)
    (hrad : ∀ r, 1 ≤ r → r ≤ d + 1 → ∀ v e : V × ℝ,
      0 < A Q H r e e → A Q H r v v = 0 → A Q H r v e = 0 → ∀ w, A Q H r v w = 0)
    (D : V) (hD : ∀ w, Q 0 D w = 0) :
    ∀ r, 1 ≤ r → r ≤ d + 1 → ∀ w, A Q H r (D, -(Q 1 D H / Q 0 H H)) w = 0 := by
  have _hv := hvanish
  obtain ⟨c, hc⟩ : ∃ c, c = Q 1 D H / Q 0 H H := ⟨_, rfl⟩
  rw [← hc]
  have ha0 := hpos 0 (Nat.zero_le _)
  have ha0' : Q 0 H H ≠ 0 := ha0.ne'
  have hcH : c * Q 0 H H = Q 1 D H := by rw [hc]; field_simp
  have hD' : Q 0 H D = 0 := by rw [hsymm]; exact hD H
  -- differentiation at r = 0 gives Q_1(D,D) = 0
  have h1 : Q 1 D D = 0 := by
    have := hderiv 0 (Nat.zero_le _) (D, 0) (H, 0)
      (fun w => by rw [A_zero]; exact hD _) (by rw [A_zero]; exact ha0)
    rw [Ad_zero] at this
    exact this
  intro r hr
  induction r, hr using Nat.le_induction with
  | base =>
    intro _
    refine hrad 1 le_rfl (by omega) (D, -c) (H, 0) ?_ ?_ ?_
    · rw [A_one]; simpa using hpos 1 hd
    · rw [A_one]; dsimp only; rw [h1, hD H, hD']; ring
    · rw [A_one]; dsimp only; linear_combination (-1 : ℝ) * hcH
  | succ r hr ih =>
    intro hrd
    obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
    have hk := ih (by omega)
    have e1 : Q (s + 1) D H + -c * Q s H H = 0 := by
      have := hk (H, 0)
      rw [A_succ_pair] at this
      exact this
    have hposH : 0 < A Q H (s + 1) (H, 0) (H, 0) := by
      rw [A_succ_pair]; simpa using hpos (s + 1) (by omega)
    have hder := hderiv (s + 1) (by omega) (D, -c) (H, 0) hk hposH
    rw [Ad_succ] at hder
    dsimp only at hder
    have hs1 : Q (s + 1) H D = Q (s + 1) D H := hsymm _ _ _
    -- the cancellation with the factors r-1, r, r+1
    have key : ((s : ℝ) + 2) * (Q (s + 2) D D - c ^ 2 * Q s H H) = 0 := by
      linear_combination hder + 2 * ((s : ℝ) + 1) * c * e1 + ((s : ℝ) + 1) * c * hs1
    have hs2 : (s : ℝ) + 2 ≠ 0 := by
      have := (Nat.cast_nonneg s : (0 : ℝ) ≤ s)
      intro h; linarith
    have hP : Q (s + 2) D D - c ^ 2 * Q s H H = 0 := (mul_eq_zero.mp key).resolve_left hs2
    show ∀ w, A Q H (s + 2) (D, -c) w = 0
    refine hrad (s + 2) (by omega) (by omega) (D, -c) (0, 1) ?_ ?_ ?_
    · rw [A_add_two]; simpa using hpos s (by omega)
    · rw [A_add_two]; dsimp only
      linear_combination hP + (-2 * c) * e1 + (-c) * hs1
    · rw [A_add_two]; dsimp only
      simp only [map_zero, LinearMap.zero_apply]
      linear_combination e1

/-- Scope: strictness (Section 2, `d ≥ 1`).
Assume the same hypotheses as `kernel_chain`, together with nondegeneracy of `Q_d`.
Then every `D ∈ ker Q_0` vanishes. The argument pairs `v ∈ ker A_{d+1}` with `H` to
get `c = 0`. It then uses `v ∈ ker A_d` to place `D` in the radical of `Q_d`. -/
theorem radical_trivial (Q : ℕ → LinearMap.BilinForm ℝ V) (H : V) (d : ℕ) (hd : 1 ≤ d)
    (hsymm : ∀ i x y, Q i x y = Q i y x)
    (hvanish : ∀ i, d < i → ∀ x y, Q i x y = 0)
    (hpos : ∀ i, i ≤ d → 0 < Q i H H)
    (hnondeg : ∀ x, (∀ w, Q d x w = 0) → x = 0)
    (hderiv : ∀ r, r ≤ d + 1 → ∀ v e : V × ℝ,
      (∀ w, A Q H r v w = 0) → 0 < A Q H r e e → Ad Q H r v v = 0)
    (hrad : ∀ r, 1 ≤ r → r ≤ d + 1 → ∀ v e : V × ℝ,
      0 < A Q H r e e → A Q H r v v = 0 → A Q H r v e = 0 → ∀ w, A Q H r v w = 0)
    (D : V) (hD : ∀ w, Q 0 D w = 0) : D = 0 := by
  have hk := kernel_chain Q H d hd hsymm hvanish hpos hderiv hrad D hD
  generalize Q 1 D H / Q 0 H H = c at hk
  have e := hk (d + 1) (by omega) le_rfl (H, 0)
  rw [A_succ_pair] at e
  have e' : Q (d + 1) D H + -c * Q d H H = 0 := e
  have hv := hvanish (d + 1) (by omega) D H
  have hca : c * Q d H H = 0 := by linear_combination hv - e'
  have hc0 : c = 0 := (mul_eq_zero.mp hca).resolve_right (hpos d le_rfl).ne'
  apply hnondeg
  intro w
  obtain ⟨s, hs⟩ : ∃ s, d = s + 1 := ⟨d - 1, by omega⟩
  have hw := hk d hd (by omega) (w, 0)
  rw [hs, A_succ_pair] at hw
  have : Q (s + 1) D w = 0 := by simpa [hc0] using hw
  rw [hs]; exact this

end SchurStep

#print axioms SchurStep.kernel_chain
#print axioms SchurStep.radical_trivial
