import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# WildConicNorm

Algebraic core of the wild norm computation at `x = 0` and the residue
identity at `D_i`, in Willy Nilsson's Brauer group computation.

Characteristic two is encoded by the hypothesis `h2 : (2 : R) = 0` in a
commutative ring `R`.

Not formalized (outside scope): Hensel's lemma for henselian DVRs.
Instead we prove an exact, purely algebraic substitute. The iteration
`u ↦ 1 + z u²`, started at `1`, has error exactly `z^(2^(k+1)-1)` after
`k` steps. Hence it solves `u + z u² = 1` exactly whenever `z` is nilpotent.
For general `z` it gives the congruence modulo that power.
No henselian lifting is asserted.
-/

namespace WildConicNorm

variable {R : Type*} [CommRing R]

/-- Norm of `1 + cθ` as product with its conjugate `1 + c(θ+1)`,
where `θ² + θ = a` and `2 = 0`. -/
theorem norm_identity (h2 : (2 : R) = 0) (a c θ : R) (hθ : θ ^ 2 + θ = a) :
    (1 + c * θ) * (1 + c * (θ + 1)) = 1 + c + a * c ^ 2 := by
  linear_combination c ^ 2 * hθ + c * θ * h2

/-- Substitution `c = e u` with `u + a e u² = 1` solves `c + a c² = e`. -/
theorem substitution (a e u : R) (hu : u + a * e * u ^ 2 = 1) :
    e * u + a * (e * u) ^ 2 = e := by
  linear_combination e * hu

/-- Consequently `1 + e` is the norm of `1 + (e u) θ`. -/
theorem norm_of_substitution (h2 : (2 : R) = 0) (a e u θ : R)
    (hθ : θ ^ 2 + θ = a) (hu : u + a * e * u ^ 2 = 1) :
    (1 + e * u * θ) * (1 + e * u * (θ + 1)) = 1 + e := by
  rw [norm_identity h2 a (e * u) θ hθ]
  linear_combination e * hu

/-- Truncated solutions: iterate `u ↦ 1 + z u²` starting at `1`. -/
def approx (z : R) : ℕ → R
  | 0 => 1
  | (k + 1) => 1 + z * approx z k ^ 2

theorem approx_zero (z : R) : approx z 0 = 1 := rfl

theorem approx_succ (z : R) (k : ℕ) :
    approx z (k + 1) = 1 + z * approx z k ^ 2 := rfl

theorem exponent_step (k : ℕ) : 2 ^ (k + 1 + 1) - 1 = (2 ^ (k + 1) - 1) * 2 + 1 := by
  have h1 : 2 ^ (k + 1 + 1) = 2 ^ (k + 1) * 2 := pow_succ 2 (k + 1)
  have hp : 0 < 2 ^ (k + 1) := pow_pos (by norm_num) _
  rw [h1]
  generalize 2 ^ (k + 1) = x at hp ⊢
  omega

theorem le_exponent (n : ℕ) : n ≤ 2 ^ (n + 1) - 1 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [exponent_step]
    generalize 2 ^ (n + 1) = x at ih ⊢
    omega

theorem pow_shape (z : R) (N : ℕ) : z ^ (N * 2 + 1) = z * (z ^ N) ^ 2 := by
  rw [pow_add, pow_mul, pow_one]
  ring

/-- Exact error after `k` iterations, for any `z`, in characteristic two. -/
theorem approx_error (h2 : (2 : R) = 0) (z : R) (k : ℕ) :
    approx z k + z * approx z k ^ 2 = 1 + z ^ (2 ^ (k + 1) - 1) := by
  induction k with
  | zero => norm_num [approx_zero]
  | succ k ih =>
    rw [approx_succ, exponent_step, pow_shape]
    linear_combination
      (z * (z ^ (2 ^ (k + 1) - 1) + approx z k + z * approx z k ^ 2 - 1)) * ih
      + (z * approx z k + 2 * z * (z * approx z k ^ 2)
          - z * approx z k * (z * approx z k ^ 2)) * h2

/-- Congruence for any `z`: the error is a multiple of `z^(2^(k+1)-1)`. -/
theorem approx_congruence (h2 : (2 : R) = 0) (z : R) (k : ℕ) :
    ∃ w : R, approx z k + z * approx z k ^ 2 - 1 = z ^ (2 ^ (k + 1) - 1) * w :=
  ⟨1, by rw [approx_error h2 z k]; ring⟩

/-- Successive iterates differ exactly by `z^(2^(k+1)-1)`. -/
theorem approx_succ_eq (h2 : (2 : R) = 0) (z : R) (k : ℕ) :
    approx z (k + 1) = approx z k + z ^ (2 ^ (k + 1) - 1) := by
  rw [approx_succ]
  linear_combination approx_error h2 z k + (1 - approx z k) * h2

/-- If `z^n = 0` with `n ≤ 2^(k+1)-1`, then the `k`-th iterate is an exact solution. -/
theorem approx_solves_of_le (h2 : (2 : R) = 0) (z : R) (n k : ℕ)
    (hz : z ^ n = 0) (hnk : n ≤ 2 ^ (k + 1) - 1) :
    approx z k + z * approx z k ^ 2 = 1 := by
  rw [approx_error h2 z k]
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hnk
  rw [hd, pow_add, hz, zero_mul, add_zero]

/-- For nilpotent `z` with `z^n = 0`, `n` iterations give an exact solution. -/
theorem approx_solves_of_pow_eq_zero (h2 : (2 : R) = 0) (z : R) (n : ℕ)
    (hz : z ^ n = 0) :
    approx z n + z * approx z n ^ 2 = 1 :=
  approx_solves_of_le h2 z n n hz (le_exponent n)

/-- Residue identity: if `y = t + a z` and `s² = a`, then `y z ≡ (t + s) z`
modulo the Artin–Schreier image `r² + r`, with `r = s z`. -/
theorem residue_identity (h2 : (2 : R) = 0) (y t a z s : R)
    (hy : y = t + a * z) (hs : s ^ 2 = a) :
    ∃ r : R, y * z = (t + s) * z + (r ^ 2 + r) :=
  ⟨s * z, by linear_combination z * hy - z ^ 2 * hs - s * z * h2⟩

/- Scope of the principal theorem: in a commutative ring of characteristic
two (`2 = 0`), let `θ² + θ = a` and `(a e)^n = 0`. Then the explicit truncated
solution `u = approx (a e) n` of `u + a e u² = 1` exhibits `1 + e` as the
norm `(1 + e u θ)(1 + e u (θ+1))`. No henselian lifting is used. -/
theorem wild_norm_truncated (h2 : (2 : R) = 0) (a e θ : R)
    (hθ : θ ^ 2 + θ = a) (n : ℕ) (hn : (a * e) ^ n = 0) :
    (1 + e * approx (a * e) n * θ) * (1 + e * approx (a * e) n * (θ + 1)) = 1 + e := by
  have hu := approx_solves_of_pow_eq_zero h2 (a * e) n hn
  exact norm_of_substitution h2 a e (approx (a * e) n) θ hθ hu

end WildConicNorm

#print axioms WildConicNorm.norm_identity
#print axioms WildConicNorm.norm_of_substitution
#print axioms WildConicNorm.approx_error
#print axioms WildConicNorm.approx_congruence
#print axioms WildConicNorm.approx_solves_of_le
#print axioms WildConicNorm.residue_identity
#print axioms WildConicNorm.wild_norm_truncated
