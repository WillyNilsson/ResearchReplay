import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NoncommRing

/-!
# PoleIdempotent

Idempotent lifting over an arbitrary (noncommutative) ring, valid in every
characteristic (including two).

* `idempotent_formula`: if `P` commutes with `e`, `P + P² = e² - e`, and `u` is an
  explicit two-sided inverse of `1 + 2P`, then `(e + P) * u` is idempotent.
  This is formula (1) of the pole note.
* `newton_idempotent`: the explicit iteration `x ↦ 3x² - 2x³` started at `e`.
  If `(e² - e)^n = 0` then the `n`-th iterate is idempotent, commutes with `e`,
  and is congruent to `e` modulo the principal error `e² - e`, with cofactor
  commuting with `e`. The error is squared at each step.

We use the Newton iteration (the alternative route allowed by the task) for the
existence statement, instead of the iteration `P ↦ (e² - e) - P²`.
-/

namespace PoleIdempotent

variable {R : Type*} [Ring R]

/-- An explicit two-sided inverse of an element commuting with `x` also commutes
with `x`. -/
theorem commute_inv_of_commute {x y u : R} (hu1 : u * y = 1) (hu2 : y * u = 1)
    (h : Commute x y) : Commute x u := by
  show x * u = u * x
  calc x * u = (u * y) * x * u := by rw [hu1, one_mul]
    _ = u * (y * x) * u := by simp only [mul_assoc]
    _ = u * (x * y) * u := by rw [← h.eq]
    _ = u * x * (y * u) := by simp only [mul_assoc]
    _ = u * x := by rw [hu2, mul_one]

/-- Scope: formula (1) of the pole note, purely algebraically, in any ring.
`u` is a two-sided inverse of `1 + 2P`. -/
theorem idempotent_formula (e P u : R) (hcomm : Commute e P)
    (hP : P + P ^ 2 = e ^ 2 - e)
    (hu1 : u * (1 + 2 * P) = 1) (hu2 : (1 + 2 * P) * u = 1) :
    IsIdempotentElem ((e + P) * u) := by
  have hPe : P * e = e * P := hcomm.eq.symm
  have hP' := hP
  rw [pow_two, pow_two] at hP'
  have he2 : e * e = P + P * P + e := (eq_sub_iff_add_eq.mp hP').symm
  have hsq : (e + P) * (e + P) = (e + P) * (1 + 2 * P) := by
    calc (e + P) * (e + P) = e * e + e * P + P * e + P * P := by noncomm_ring
      _ = (P + P * P + e) + e * P + e * P + P * P := by rw [he2, hPe]
      _ = (e + P) * (1 + 2 * P) := by noncomm_ring
  have hc : Commute (e + P) (1 + 2 * P) := by
    show (e + P) * (1 + 2 * P) = (1 + 2 * P) * (e + P)
    calc (e + P) * (1 + 2 * P) = e + 2 * (e * P) + P + 2 * (P * P) := by noncomm_ring
      _ = e + 2 * (P * e) + P + 2 * (P * P) := by rw [hPe]
      _ = (1 + 2 * P) * (e + P) := by noncomm_ring
  have hcu : Commute (e + P) u := commute_inv_of_commute hu1 hu2 hc
  show (e + P) * u * ((e + P) * u) = (e + P) * u
  calc (e + P) * u * ((e + P) * u) = (e + P) * (u * (e + P)) * u := by
        simp only [mul_assoc]
    _ = (e + P) * ((e + P) * u) * u := by rw [← hcu.eq]
    _ = ((e + P) * (e + P)) * u * u := by simp only [mul_assoc]
    _ = (e + P) * ((1 + 2 * P) * u) * u := by rw [hsq]; simp only [mul_assoc]
    _ = (e + P) * u := by rw [hu2, mul_one]

/-- One Newton step for idempotents. -/
def newtonStep (x : R) : R := 3 * x ^ 2 - 2 * x ^ 3

/-- The iterates of `newtonStep` starting at `e`. -/
def newtonIter (e : R) : ℕ → R
  | 0 => e
  | k + 1 => newtonStep (newtonIter e k)

theorem newtonIter_zero (e : R) : newtonIter e 0 = e := rfl

theorem newtonIter_succ (e : R) (k : ℕ) :
    newtonIter e (k + 1) = newtonStep (newtonIter e k) := rfl

/-- The error of a Newton step is the square of the old error times a polynomial. -/
theorem step_error (x : R) :
    (newtonStep x) ^ 2 - newtonStep x = (x ^ 2 - x) ^ 2 * (4 * (x ^ 2 - x) - 3) := by
  unfold newtonStep
  noncomm_ring

theorem step_diff (x : R) :
    newtonStep x - x = -(x ^ 2 - x) * (2 * x - 1) := by
  unfold newtonStep
  noncomm_ring

theorem le_two_pow (n : ℕ) : n ≤ 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    have h1 : 0 < 2 ^ k := Nat.pos_of_ne_zero (pow_ne_zero k (by norm_num : (2:ℕ) ≠ 0))
    rw [pow_succ]
    omega

/-- Invariant of the Newton iteration: after `k` steps the error lies in
`r^(2^k)` and the displacement from `e` lies in `r`, with cofactors commuting
with `e`, where `r = e² - e`. -/
theorem newton_invariant (e r : R) (hr : r = e ^ 2 - e) (k : ℕ) :
    Commute (newtonIter e k) e ∧ ∃ c d : R, Commute c e ∧ Commute d e ∧
      (newtonIter e k) ^ 2 - newtonIter e k = r ^ (2 ^ k) * c ∧
      newtonIter e k - e = r * d := by
  have hrE : Commute r e := by
    rw [hr]; exact ((Commute.refl e).pow_left 2).sub_left (Commute.refl e)
  induction k with
  | zero =>
    refine ⟨Commute.refl e, 1, 0, Commute.one_left e, Commute.zero_left e, ?_, ?_⟩
    · rw [newtonIter_zero, hr]; simp
    · rw [newtonIter_zero]; simp
  | succ k ih =>
    obtain ⟨hx, c, d, hc, hd, h1, h2⟩ := ih
    rw [newtonIter_succ]
    set x := newtonIter e k with hxdef
    have hcR : Commute r c := by
      rw [hr]; exact (hc.symm.pow_left 2).sub_left hc.symm
    have hk : 1 ≤ 2 ^ k :=
      Nat.one_le_iff_ne_zero.mpr (pow_ne_zero k (by norm_num : (2:ℕ) ≠ 0))
    have hsE : Commute (x ^ 2 - x) e := (hx.pow_left 2).sub_left hx
    have h2x : Commute (2 * x - 1) e :=
      ((Commute.ofNat_left 2 e).mul_left hx).sub_left (Commute.one_left e)
    have e1 : r ^ (2 ^ (k + 1)) = r ^ (2 ^ k) * r ^ (2 ^ k) := by
      rw [pow_succ (2:ℕ) k, pow_mul, pow_two]
    have hm : Commute c (r ^ (2 ^ k)) := (hcR.pow_left (2 ^ k)).symm
    have hsq : (x ^ 2 - x) ^ 2 = r ^ (2 ^ (k + 1)) * (c * c) := by
      rw [h1, e1, pow_two]
      calc r ^ (2 ^ k) * c * (r ^ (2 ^ k) * c)
            = r ^ (2 ^ k) * (c * r ^ (2 ^ k)) * c := by simp only [mul_assoc]
        _ = r ^ (2 ^ k) * (r ^ (2 ^ k) * c) * c := by rw [hm.eq]
        _ = r ^ (2 ^ k) * r ^ (2 ^ k) * (c * c) := by simp only [mul_assoc]
    have hd2 : r ^ (2 ^ k) = r * r ^ (2 ^ k - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hk]
    refine ⟨?_, c * c * (4 * (x ^ 2 - x) - 3), d - r ^ (2 ^ k - 1) * c * (2 * x - 1),
      ?_, ?_, ?_, ?_⟩
    · unfold newtonStep
      exact ((Commute.ofNat_left 3 e).mul_left (hx.pow_left 2)).sub_left
        ((Commute.ofNat_left 2 e).mul_left (hx.pow_left 3))
    · exact (hc.mul_left hc).mul_left
        (((Commute.ofNat_left 4 e).mul_left hsE).sub_left (Commute.ofNat_left 3 e))
    · exact hd.sub_left (((hrE.pow_left _).mul_left hc).mul_left h2x)
    · calc (newtonStep x) ^ 2 - newtonStep x
            = (x ^ 2 - x) ^ 2 * (4 * (x ^ 2 - x) - 3) := step_error x
        _ = r ^ (2 ^ (k + 1)) * (c * c) * (4 * (x ^ 2 - x) - 3) := by rw [hsq]
        _ = r ^ (2 ^ (k + 1)) * (c * c * (4 * (x ^ 2 - x) - 3)) := by
            simp only [mul_assoc]
    · calc newtonStep x - e = (newtonStep x - x) + (x - e) := by abel
        _ = -(x ^ 2 - x) * (2 * x - 1) + r * d := by rw [step_diff, h2]
        _ = -(r * r ^ (2 ^ k - 1) * c) * (2 * x - 1) + r * d := by rw [h1, hd2]
        _ = r * (d - r ^ (2 ^ k - 1) * c * (2 * x - 1)) := by noncomm_ring

/-- Scope: constructive idempotent lifting for arbitrary nilpotence index `n`
of the error `e² - e`, in any ring. The `n`-th Newton iterate is idempotent,
commutes with `e`, and equals `e + (e² - e) d` with `d` commuting with `e`. -/
theorem newton_idempotent (e : R) (n : ℕ) (hn : (e ^ 2 - e) ^ n = 0) :
    IsIdempotentElem (newtonIter e n) ∧ Commute (newtonIter e n) e ∧
      ∃ d : R, Commute d e ∧ newtonIter e n = e + (e ^ 2 - e) * d := by
  obtain ⟨hx, c, d, _hc, hd, h1, h2⟩ := newton_invariant e (e ^ 2 - e) rfl n
  have hz : (e ^ 2 - e) ^ (2 ^ n) = 0 := by
    rw [← Nat.sub_add_cancel (le_two_pow n), pow_add, hn, mul_zero]
  refine ⟨?_, hx, d, hd, (sub_eq_iff_eq_add').mp h2⟩
  have h0 : (newtonIter e n) ^ 2 - newtonIter e n = 0 := by rw [h1, hz, zero_mul]
  show newtonIter e n * newtonIter e n = newtonIter e n
  rw [← pow_two]
  exact sub_eq_zero.mp h0

/-- Scope: existence form of the nilpotent idempotent lifting. -/
theorem exists_idempotent_lift (e : R) (n : ℕ) (hn : (e ^ 2 - e) ^ n = 0) :
    ∃ f : R, IsIdempotentElem f ∧ Commute f e ∧
      ∃ d : R, Commute d e ∧ f = e + (e ^ 2 - e) * d :=
  ⟨newtonIter e n, newton_idempotent e n hn⟩

end PoleIdempotent

#print axioms PoleIdempotent.idempotent_formula
#print axioms PoleIdempotent.newton_idempotent
#print axioms PoleIdempotent.exists_idempotent_lift
