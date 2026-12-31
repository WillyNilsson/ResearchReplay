import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.RingTheory.TwoSidedIdeal.Operations
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# SliceIdempotent

Constructive idempotent lifting in a (not necessarily commutative) ring:
if `(x^2 - x)^N = 0`, iterating `f(y) = 3 y^2 - 2 y^3` exactly `N` times
produces an idempotent `e` which
* maps to `φ x` under every ring hom `φ` killing `x^2 - x`,
* lies in every (left, hence every two-sided) ideal containing `x`,
* is fixed by every additive anti-endomorphism (e.g. an involution) fixing `x`.

This is only the lifting step of the splitting lemma in the manuscript.
-/

namespace SliceIdempotent

variable {R : Type*} [Ring R]

/-- The error of `y` from being idempotent: `y^2 - y`. -/
def err (y : R) : R := y * y - y

/-- The lifting polynomial `f(y) = 3 y^2 - 2 y^3`. -/
def f (y : R) : R := 3 * (y * y) - 2 * (y * y * y)

/-- The cofactor `g(y) = 4 y^2 - 4 y - 3`, written without numerals. -/
def g (y : R) : R := y * y + y * y + y * y + y * y - (y + y + y + y) - (1 + 1 + 1)

/-- The iterates `x, f x, f (f x), ...`. -/
def iter (x : R) : ℕ → R
  | 0 => x
  | n + 1 => f (iter x n)

lemma f_eq (y : R) : f y = y * y + y * y + y * y - (y * y * y + y * y * y) := by
  have h3 : (3 : R) = 1 + 1 + 1 := by norm_num
  have h2 : (2 : R) = 1 + 1 := by norm_num
  unfold f
  rw [h3, h2]
  simp only [add_mul, one_mul]

/-- Explicit identity: `f(y)^2 - f(y) = (y^2 - y)^2 (4 y^2 - 4 y - 3)`. -/
theorem sq_err (y : R) : err (f y) = err y * err y * g y := by
  rw [f_eq]
  unfold err g
  noncomm_ring

lemma comm_err_g (y : R) : Commute (err y) (g y) := by
  show err y * g y = g y * err y
  unfold err g
  noncomm_ring

/-- The error squares: if `(y^2-y)^(2m) = 0` then `(f(y)^2 - f(y))^m = 0`. -/
lemma err_pow (y : R) (m : ℕ) (h : (err y) ^ (2 * m) = 0) : (err (f y)) ^ m = 0 := by
  have hc : Commute (err y * err y) (g y) := (comm_err_g y).mul_left (comm_err_g y)
  rw [sq_err, hc.mul_pow, show err y * err y = err y ^ 2 from (sq _).symm,
    ← pow_mul, h, zero_mul]

lemma iter_err (x : R) : ∀ n m : ℕ, (err x) ^ (2 ^ n * m) = 0 → (err (iter x n)) ^ m = 0
  | 0, m, h => by simpa [iter] using h
  | n + 1, m, h => by
    apply err_pow
    apply iter_err x n
    rw [show 2 ^ n * (2 * m) = 2 ^ (n + 1) * m by ring]
    exact h

lemma le_two_pow (n : ℕ) : n ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hk : 0 < 2 ^ k := pow_pos (by norm_num) k
    rw [pow_succ]
    omega

lemma f_fixed (p : R) (h : p * p = p) : f p = p := by
  have h3 : p * p * p = p := by rw [h, h]
  rw [f_eq, h3, h]
  abel

lemma iter_idem (x : R) (N : ℕ) (h : (x ^ 2 - x) ^ N = 0) :
    iter x N * iter x N = iter x N := by
  have hx : (err x) ^ N = 0 := by
    rw [show err x = x ^ 2 - x by unfold err; rw [sq]]
    exact h
  have h1 : (err x) ^ (2 ^ N * 1) = 0 := by
    rw [mul_one]
    exact pow_eq_zero_of_le (le_two_pow N) hx
  have := iter_err x N 1 h1
  rw [pow_one] at this
  unfold err at this
  exact sub_eq_zero.mp this

lemma iter_hom {S : Type*} [Ring S] (φ : R →+* S) (x : R) (hφ : φ (x ^ 2 - x) = 0) :
    ∀ n : ℕ, φ (iter x n) = φ x := by
  have hp : φ x * φ x = φ x := by
    rw [map_sub, map_pow, sq] at hφ
    exact sub_eq_zero.mp hφ
  have hf : ∀ y : R, φ (f y) = f (φ y) := by
    intro y
    rw [f_eq, f_eq]
    simp only [map_add, map_sub, map_mul]
  intro n
  induction n with
  | zero => rfl
  | succ k ih =>
    show φ (f (iter x k)) = φ x
    rw [hf, ih, f_fixed _ hp]

lemma iter_mem (I : Ideal R) (x : R) (hx : x ∈ I) : ∀ n : ℕ, iter x n ∈ I := by
  have hf : ∀ y : R, y ∈ I → f y ∈ I := by
    intro y hy
    have a : y * y ∈ I := I.mul_mem_left y hy
    have b : y * y * y ∈ I := I.mul_mem_left (y * y) hy
    rw [f_eq]
    exact I.sub_mem (I.add_mem (I.add_mem a a) a) (I.add_mem b b)
  intro n
  induction n with
  | zero => exact hx
  | succ k ih => exact hf _ ih

lemma iter_anti (σ : R →+ R) (hσ : ∀ a b : R, σ (a * b) = σ b * σ a) (x : R) (hx : σ x = x) :
    ∀ n : ℕ, σ (iter x n) = iter x n := by
  have hf : ∀ y : R, σ y = y → σ (f y) = f y := by
    intro y hy
    rw [f_eq]
    simp only [map_add, map_sub, hσ, hy, mul_assoc]
  intro n
  induction n with
  | zero => exact hx
  | succ k ih => exact hf _ ih

/-- Scope: idempotent lifting step only. For a not necessarily commutative ring `R`
and `x` with `(x^2 - x)^N = 0`, the `N`-th iterate `e` of `f(y) = 3y^2 - 2y^3`
starting at `x` is idempotent, maps to `φ x` under every ring hom `φ` with
`φ (x^2 - x) = 0`, lies in every ideal containing `x` (`Ideal R` = left ideals in the
noncommutative setting, so in particular every two-sided ideal), and is fixed by every
additive anti-endomorphism (e.g. an involution) fixing `x`. -/
theorem idempotent_lift (x : R) (N : ℕ) (h : (x ^ 2 - x) ^ N = 0) :
    iter x N * iter x N = iter x N ∧
    (∀ (S : Type*) [Ring S] (φ : R →+* S), φ (x ^ 2 - x) = 0 → φ (iter x N) = φ x) ∧
    (∀ I : Ideal R, x ∈ I → iter x N ∈ I) ∧
    (∀ σ : R →+ R, (∀ a b : R, σ (a * b) = σ b * σ a) → σ x = x →
      σ (iter x N) = iter x N) := by
  refine ⟨iter_idem x N h, ?_, ?_, ?_⟩
  · intro S _ φ hφ
    exact iter_hom φ x hφ N
  · intro I hx
    exact iter_mem I x hx N
  · intro σ hσ hx
    exact iter_anti σ hσ x hx N

end SliceIdempotent

#print axioms SliceIdempotent.sq_err
#print axioms SliceIdempotent.idempotent_lift
