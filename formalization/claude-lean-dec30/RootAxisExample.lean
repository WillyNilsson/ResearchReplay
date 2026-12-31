import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# RootAxisExample

Concrete integer checks for the two-axis lattice example.

Both `K` and `R` are `diag(2,-4)`, with bilinear form `B` below.
We take `v₀ = (7,1)` in `K` and `H₁ = (1,0)`, `H₂ = (4,1)` in `R`.

Not formalized here:
* The derivation of the lists of `c` from the Proposition `make` in the manuscript.
  We verify the nonresidue exclusions for the stated values `-2` and `-2, -12/7, -6/7`.
* The claim that the Pell solutions induce isometries.
  We verify only the Pell identities themselves.

Convention for the exclusions. The rescaled axis form is `diag(a, -47 b)`.
For `c = p/q` with `q` coprime to `47`, the representation `a X² - 47 b Y² = c Z²`
is cleared of denominators to `q a X² - 47 q b Y² = p Z²`.
We show that it has no integer solution with `47 ∤ Z`.
-/

namespace RootAxisExample

/-- The form `diag(2,-4)` on `ℤ²`. -/
def B (u v : ℤ × ℤ) : ℤ := 2 * u.1 * v.1 - 4 * u.2 * v.2

-- Scope: `(2,7)` is perpendicular to `v₀ = (7,1)` in `K`, has square `-188`, is primitive,
-- and generates all integral perpendicular vectors.
theorem perp_line :
    B (7, 1) (2, 7) = 0 ∧ B (2, 7) (2, 7) = -188 ∧ B (7, 1) (7, 1) = 94 ∧
    (∃ u v : ℤ, u * 2 + v * 7 = 1) ∧
    ∀ a b : ℤ, B (7, 1) (a, b) = 0 → ∃ k : ℤ, a = 2 * k ∧ b = 7 * k := by
  refine ⟨by norm_num [B], by norm_num [B], by norm_num [B], ⟨-3, 1, by norm_num⟩, ?_⟩
  intro a b h
  have h' : 2 * 7 * a - 4 * 1 * b = 0 := h
  exact ⟨a / 2, by omega, by omega⟩

-- Scope: the square of `H₂`, and the perpendicular lines `(0,1)` and `(1,2)` of `H₁` and `H₂` in `R`.
theorem H_data :
    B (4, 1) (4, 1) = 28 ∧ B (1, 0) (1, 0) = 2 ∧ B (1, 0) (0, 1) = 0 ∧
    B (4, 1) (1, 2) = 0 ∧ B (0, 1) (0, 1) = -4 ∧ B (1, 2) (1, 2) = -14 := by
  refine ⟨by norm_num [B], by norm_num [B], by norm_num [B], by norm_num [B],
    by norm_num [B], by norm_num [B]⟩

/-- Roots `(x,y)` of `R` satisfy `x² - 2y² = -1`, which means square `-2`.
Each one has `|y| < 2|x|`, and its pairings with `H₁` and `H₂` have the same strict sign. -/
theorem root_same_side (x y : ℤ) (h : x ^ 2 - 2 * y ^ 2 = -1) :
    y ^ 2 < 4 * x ^ 2 ∧ 0 < B (1, 0) (x, y) * B (4, 1) (x, y) := by
  have hy : y ≠ 0 := by
    rintro rfl
    nlinarith [sq_nonneg x]
  have hy0 : 0 < y ^ 2 := by
    rcases lt_or_gt_of_ne hy with h1 | h1 <;> nlinarith
  have hy1 : 1 ≤ y ^ 2 := by omega
  have hdiff : 0 < 4 * x ^ 2 - y ^ 2 := by linarith
  have hx0 : 0 < x ^ 2 := by linarith
  refine ⟨by linarith, ?_⟩
  have hprod : 0 < (2 * x ^ 2 - x * y) * (2 * x ^ 2 + x * y) := by
    have e2 : (2 * x ^ 2 - x * y) * (2 * x ^ 2 + x * y) = x ^ 2 * (4 * x ^ 2 - y ^ 2) := by
      ring
    rw [e2]
    exact mul_pos hx0 hdiff
  have hp : 0 < 2 * x ^ 2 - x * y := by
    by_contra hn
    push_neg at hn
    have hq : 0 < 2 * x ^ 2 + x * y := by linarith
    nlinarith
  have e : B (1, 0) (x, y) * B (4, 1) (x, y)
      = (2 * 1 * x - 4 * 0 * y) * (2 * 4 * x - 4 * 1 * y) := rfl
  rw [e]
  have e3 : (2 * 1 * x - 4 * 0 * y) * (2 * 4 * x - 4 * 1 * y) = 8 * (2 * x ^ 2 - x * y) := by
    ring
  rw [e3]
  linarith

theorem pow_emod47 (Z : ℤ) (n : ℕ) : Z ^ n % 47 = (Z % 47) ^ n % 47 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, Int.mul_emod, ih]
    conv_rhs => rw [Int.mul_emod, Int.emod_emod]

/-- Fermat's little theorem for the prime `47`, checked over all residues. -/
theorem fermat47 (Z : ℤ) (hZ : ¬ (47 : ℤ) ∣ Z) : (47 : ℤ) ∣ Z ^ 46 - 1 := by
  have h0 : Z % 47 ≠ 0 := fun h => hZ (Int.dvd_of_emod_eq_zero h)
  have h1 : 0 ≤ Z % 47 := Int.emod_nonneg Z (by norm_num)
  have h2 : Z % 47 < 47 := Int.emod_lt_of_pos Z (by norm_num)
  apply Int.dvd_of_emod_eq_zero
  rw [Int.sub_emod, pow_emod47]
  obtain ⟨a, ha⟩ : ∃ a, a = Z % 47 := ⟨_, rfl⟩
  rw [← ha] at h0 h1 h2 ⊢
  interval_cases a <;> first | (norm_num at h0; done) | norm_num

/-- The squares modulo `47`, obtained by exhausting all residues. -/
theorem sq_mem (t : ℤ) :
    t^2 % 47 = 0 ∨ t^2 % 47 = 1 ∨ t^2 % 47 = 2 ∨ t^2 % 47 = 3 ∨ t^2 % 47 = 4 ∨
    t^2 % 47 = 6 ∨ t^2 % 47 = 7 ∨ t^2 % 47 = 8 ∨ t^2 % 47 = 9 ∨ t^2 % 47 = 12 ∨
    t^2 % 47 = 14 ∨ t^2 % 47 = 16 ∨ t^2 % 47 = 17 ∨ t^2 % 47 = 18 ∨ t^2 % 47 = 21 ∨
    t^2 % 47 = 24 ∨ t^2 % 47 = 25 ∨ t^2 % 47 = 27 ∨ t^2 % 47 = 28 ∨ t^2 % 47 = 32 ∨
    t^2 % 47 = 34 ∨ t^2 % 47 = 36 ∨ t^2 % 47 = 37 ∨ t^2 % 47 = 42 := by
  rw [pow_emod47 t 2]
  have h1 : 0 ≤ t % 47 := Int.emod_nonneg t (by norm_num)
  have h2 : t % 47 < 47 := Int.emod_lt_of_pos t (by norm_num)
  obtain ⟨a, ha⟩ : ∃ a, a = t % 47 := ⟨_, rfl⟩
  rw [← ha] at h1 h2 ⊢
  interval_cases a <;> norm_num

/-- General exclusion: if `P*A` is a nonsquare modulo `47`, then
`A X² - 47 M Y² = P Z²` has no integer solution with `47 ∤ Z`. -/
theorem excl (A P M X Y Z : ℤ) (hN : ∀ t : ℤ, ¬ (47 : ℤ) ∣ t ^ 2 - P * A)
    (hZ : ¬ (47 : ℤ) ∣ Z) (h : A * X ^ 2 - 47 * M * Y ^ 2 = P * Z ^ 2) : False := by
  have hf := fermat47 Z hZ
  apply hN (A * X * Z ^ 45)
  have key : (A * X * Z ^ 45) ^ 2 - P * A
      = P * A * ((Z ^ 46 - 1) * (Z ^ 46 + 1)) + 47 * (A * M * Y ^ 2 * (Z ^ 45) ^ 2) := by
    linear_combination (A * (Z ^ 45) ^ 2) * h
  rw [key]
  exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hf _) _) (dvd_mul_right _ _)

-- Scope: the exclusion for axis 1, with form `diag(1,-94)` and `c = -2`, at the prime `47`.
theorem axis1_excl (X Y Z : ℤ) (hZ : ¬ (47 : ℤ) ∣ Z) : X ^ 2 - 94 * Y ^ 2 ≠ -2 * Z ^ 2 := by
  intro h
  refine excl 1 (-2) 2 X Y Z ?_ hZ (by linarith)
  intro t ht
  have := sq_mem t
  omega

-- Scope: the exclusions for axis 2, with form `diag(7,-47)` and `c ∈ {-2, -12/7, -6/7}`
-- with denominators cleared by `q = 1, 7, 7`, at the prime `47`.
theorem axis2_excl (X Y Z : ℤ) (hZ : ¬ (47 : ℤ) ∣ Z) :
    7 * X ^ 2 - 47 * Y ^ 2 ≠ -2 * Z ^ 2 ∧
    7 * (7 * X ^ 2 - 47 * Y ^ 2) ≠ -12 * Z ^ 2 ∧
    7 * (7 * X ^ 2 - 47 * Y ^ 2) ≠ -6 * Z ^ 2 := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · refine excl 7 (-2) 1 X Y Z ?_ hZ (by linarith)
    intro t ht
    have := sq_mem t
    omega
  · refine excl 49 (-12) 7 X Y Z ?_ hZ (by linarith)
    intro t ht
    have := sq_mem t
    omega
  · refine excl 49 (-6) 7 X Y Z ?_ hZ (by linarith)
    intro t ht
    have := sq_mem t
    omega

-- Scope: the two Pell identities, for `r² - 94 s²` and `r² - 329 s²`. The isometry claim is not formalized.
theorem pell_checks :
    (2143295 : ℤ) ^ 2 - 94 * 221064 ^ 2 = 1 ∧ (2376415 : ℤ) ^ 2 - 329 * 131016 ^ 2 = 1 := by
  norm_num

end RootAxisExample

#print axioms RootAxisExample.perp_line
#print axioms RootAxisExample.H_data
#print axioms RootAxisExample.root_same_side
#print axioms RootAxisExample.axis1_excl
#print axioms RootAxisExample.axis2_excl
#print axioms RootAxisExample.pell_checks
