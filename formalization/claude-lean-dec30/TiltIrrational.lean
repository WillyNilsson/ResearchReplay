import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# TiltIrrational

Arithmetic criterion for the polarized ray, in real coordinates.

Here `h : ℚ` plays the role of `H²` (rational, nonzero), and `β : ℝ` is irrational.
Irrationality is stated explicitly as `∀ r : ℚ, β ≠ r`.
The plane is spanned by `(1, β, h β² / 2)` and `(0, 1, h β)`.
-/

namespace TiltIrrational

/-- The rational vector `(q0, q1, q2)` lies in the real plane spanned by
`(1, β, h β²/2)` and `(0, 1, h β)`. -/
def InPlane (h : ℚ) (β : ℝ) (q0 q1 q2 : ℚ) : Prop :=
  ∃ s t : ℝ, (q0 : ℝ) = s * 1 + t * 0 ∧
    (q1 : ℝ) = s * β + t * 1 ∧
    (q2 : ℝ) = s * ((h : ℝ) * β ^ 2 / 2) + t * ((h : ℝ) * β)

/-- A rational vector of the plane with first coordinate zero is the zero vector
(this is where irrationality of `β` is used). -/
lemma first_zero (h : ℚ) (hh : h ≠ 0) (β : ℝ) (hβ : ∀ r : ℚ, β ≠ (r : ℝ))
    {q1 q2 : ℚ} (H : InPlane h β 0 q1 q2) : q1 = 0 ∧ q2 = 0 := by
  obtain ⟨s, t, e0, e1, e2⟩ := H
  push_cast at e0
  have hs : s = 0 := by linear_combination -e0
  have ht : (q1 : ℝ) = t := by linear_combination e1 + β * hs
  have e2' : (q2 : ℝ) = (q1 : ℝ) * (h : ℝ) * β := by
    linear_combination e2 + ((h : ℝ) * β ^ 2 / 2) * hs - ((h : ℝ) * β) * ht
  by_cases hq : q1 = 0
  · refine ⟨hq, ?_⟩
    have : (q2 : ℝ) = 0 := by rw [e2', hq]; push_cast; ring
    exact_mod_cast this
  · exfalso
    have hne : (q1 : ℝ) * (h : ℝ) ≠ 0 :=
      mul_ne_zero (by exact_mod_cast hq) (by exact_mod_cast hh)
    apply hβ (q2 / (q1 * h))
    push_cast
    rw [eq_div_iff hne]
    linear_combination -e2'

/-- Any rational vector of the plane has nonzero first coordinate unless it is zero. -/
lemma first_ne_zero (h : ℚ) (hh : h ≠ 0) (β : ℝ) (hβ : ∀ r : ℚ, β ≠ (r : ℝ))
    {q0 q1 q2 : ℚ} (hnz : ¬(q0 = 0 ∧ q1 = 0 ∧ q2 = 0)) (H : InPlane h β q0 q1 q2) :
    q0 ≠ 0 := by
  intro h0
  subst h0
  exact hnz ⟨rfl, first_zero h hh β hβ H⟩

-- Scope: main criterion. For rational h = H² ≠ 0 and irrational β, the plane spanned by
-- (1, β, hβ²/2), (0, 1, hβ) contains a nonzero rational vector iff β is a root of a
-- rational polynomial of degree exactly two.
theorem rational_vector_iff (h : ℚ) (hh : h ≠ 0) (β : ℝ) (hβ : ∀ r : ℚ, β ≠ (r : ℝ)) :
    (∃ q0 q1 q2 : ℚ, ¬(q0 = 0 ∧ q1 = 0 ∧ q2 = 0) ∧ InPlane h β q0 q1 q2) ↔
      ∃ a b c : ℚ, a ≠ 0 ∧ (a : ℝ) * β ^ 2 + (b : ℝ) * β + (c : ℝ) = 0 := by
  constructor
  · rintro ⟨q0, q1, q2, hnz, H⟩
    have h0 : q0 ≠ 0 := first_ne_zero h hh β hβ hnz H
    obtain ⟨s, t, e0, e1, e2⟩ := H
    have hs : s = q0 := by linear_combination -e0
    have ht : t = q1 - q0 * β := by linear_combination -e1 - β * hs
    have key : (q2 : ℝ) = (h : ℝ) * ((q1 : ℝ) * β - (q0 : ℝ) * β ^ 2 / 2) := by
      linear_combination e2 + ((h : ℝ) * β ^ 2 / 2) * hs + ((h : ℝ) * β) * ht
    have hhR : (h : ℝ) ≠ 0 := by exact_mod_cast hh
    have hq : (q2 : ℝ) / (h : ℝ) = (q1 : ℝ) * β - (q0 : ℝ) * β ^ 2 / 2 := by
      rw [div_eq_iff hhR]
      linear_combination key
    refine ⟨q0 / 2, -q1, q2 / h, div_ne_zero h0 two_ne_zero, ?_⟩
    push_cast
    linear_combination hq
  · rintro ⟨a, b, c, ha, hroot⟩
    refine ⟨2 * a, -b, h * c, ?_, ?_⟩
    · rintro ⟨h1, _, _⟩
      exact ha (by linarith)
    · refine ⟨2 * (a : ℝ), -(b : ℝ) - 2 * (a : ℝ) * β, ?_, ?_, ?_⟩
      · push_cast; ring
      · push_cast; ring
      · push_cast
        have hc : (c : ℝ) = -((a : ℝ) * β ^ 2) - (b : ℝ) * β := by linear_combination hroot
        rw [hc]
        ring

-- Scope: uniqueness of the rational line. Any two nonzero rational vectors in the plane
-- are rational multiples of each other (proved by subtracting normalized representations).
theorem rational_line_unique (h : ℚ) (hh : h ≠ 0) (β : ℝ) (hβ : ∀ r : ℚ, β ≠ (r : ℝ))
    (q0 q1 q2 p0 p1 p2 : ℚ)
    (hq : ¬(q0 = 0 ∧ q1 = 0 ∧ q2 = 0)) (Hq : InPlane h β q0 q1 q2)
    (_hp : ¬(p0 = 0 ∧ p1 = 0 ∧ p2 = 0)) (Hp : InPlane h β p0 p1 p2) :
    ∃ r : ℚ, p0 = r * q0 ∧ p1 = r * q1 ∧ p2 = r * q2 := by
  have hq0 : q0 ≠ 0 := first_ne_zero h hh β hβ hq Hq
  have hq0R : (q0 : ℝ) ≠ 0 := by exact_mod_cast hq0
  obtain ⟨s, t, e0, e1, e2⟩ := Hq
  obtain ⟨s', t', e0', e1', e2'⟩ := Hp
  have hr : (p0 : ℝ) / (q0 : ℝ) * (q0 : ℝ) = (p0 : ℝ) := div_mul_cancel₀ _ hq0R
  have Hd : InPlane h β 0 (p1 - p0 / q0 * q1) (p2 - p0 / q0 * q2) := by
    refine ⟨s' - (p0 : ℝ) / (q0 : ℝ) * s, t' - (p0 : ℝ) / (q0 : ℝ) * t, ?_, ?_, ?_⟩
    · push_cast
      linear_combination e0' - ((p0 : ℝ) / (q0 : ℝ)) * e0 + hr
    · push_cast
      linear_combination e1' - ((p0 : ℝ) / (q0 : ℝ)) * e1
    · push_cast
      linear_combination e2' - ((p0 : ℝ) / (q0 : ℝ)) * e2
  obtain ⟨d1, d2⟩ := first_zero h hh β hβ Hd
  refine ⟨p0 / q0, (div_mul_cancel₀ p0 hq0).symm, ?_, ?_⟩
  · linarith [sub_eq_zero.mp d1]
  · linarith [sub_eq_zero.mp d2]

end TiltIrrational

#print axioms TiltIrrational.rational_vector_iff
#print axioms TiltIrrational.rational_line_unique
