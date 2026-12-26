import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Small Gaussian digits for the coordinate rotations

The pair `gauss n` denotes the real and imaginary parts of (3+4i)^n.
The relation `Expansion n x y u v` encodes a decomposition of (x+iy)/5^n
into the integral residue u+iv and a digit from {0,1,2,3,4} times each
of z^j and z^(-j), for j=1,...,n and z=(3+4i)/5.
-/
namespace WordDigits

def gauss : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n+1 => (3 * (gauss n).1 - 4 * (gauss n).2,
            4 * (gauss n).1 + 3 * (gauss n).2)

theorem modFive (n : ℕ) :
    (gauss (n+1)).1 % 5 = 3 ∧ (gauss (n+1)).2 % 5 = 4 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [gauss]
    dsimp only
    omega

theorem normSq (n : ℕ) :
    (gauss n).1 ^ 2 + (gauss n).2 ^ 2 = ((5:ℤ) ^ n) ^ 2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [gauss, pow_succ (5:ℤ) n]
    dsimp only
    nlinarith

theorem absBounds (n : ℕ) :
    |(gauss n).1| ≤ (5:ℤ) ^ n ∧ |(gauss n).2| ≤ (5:ℤ) ^ n := by
  have hp : (0:ℤ) ≤ 5^n := pow_nonneg (by decide) _
  have hn := normSq n
  rw [abs_le, abs_le]
  constructor <;> constructor <;> nlinarith [sq_nonneg (gauss n).1, sq_nonneg (gauss n).2]

theorem digitReduction (n : ℕ) (x y : ℤ) :
    ∃ a b p q : ℤ, (0 ≤ a ∧ a ≤ 4) ∧ (0 ≤ b ∧ b ≤ 4) ∧
      x = 5 * p + (a+b) * (gauss (n+1)).1 ∧
      y = 5 * q + (a-b) * (gauss (n+1)).2 := by
  let a := (x + 2*y) % 5
  let b := (x - 2*y) % 5
  obtain ⟨hr, hi⟩ := modFive n
  have hx : ((a+b)*(gauss (n+1)).1) % 5 = x % 5 := by
    rw [Int.mul_emod, hr]
    unfold a b
    omega
  have hy : ((a-b)*(gauss (n+1)).2) % 5 = y % 5 := by
    rw [Int.mul_emod, hi]
    unfold a b
    omega
  refine ⟨a, b, (x-(a+b)*(gauss (n+1)).1)/5, (y-(a-b)*(gauss (n+1)).2)/5,
    ?_, ?_, ?_, ?_⟩
  · unfold a; omega
  · unfold b; omega
  · omega
  · omega

/-- One step records two bounded digits and the resulting smaller denominator. -/
inductive Expansion : ℕ → ℤ → ℤ → ℤ → ℤ → Prop where
  | base (u v : ℤ) : Expansion 0 u v u v
  | step {n : ℕ} {x y p q u v : ℤ} (a b : ℤ)
      (ha : 0 ≤ a ∧ a ≤ 4) (hb : 0 ≤ b ∧ b ≤ 4)
      (hx : x = 5 * p + (a+b) * (gauss (n+1)).1)
      (hy : y = 5 * q + (a-b) * (gauss (n+1)).2)
      (prev : Expansion n p q u v) : Expansion (n+1) x y u v

private theorem nextBound (n : ℕ) {x u p c z : ℤ}
    (hx : x = 5 * p + c * z) (hc : |c| ≤ 8) (hz : |z| ≤ (5:ℤ)^(n+1))
    (ih : 5^n * |u| ≤ |p| + 8 * n * 5^n) :
    5^(n+1) * |u| ≤ |x| + 8 * (↑(n+1) : ℤ) * 5^(n+1) := by
  have he : |c*z| ≤ 8 * (5:ℤ)^(n+1) := by
    rw [abs_mul]
    exact mul_le_mul hc hz (abs_nonneg z) (by decide)
  have he' : 5 * |p| ≤ |x| + 8 * (5:ℤ)^(n+1) := by
    calc
      5 * |p| = |5*p| := by rw [abs_mul, abs_of_nonneg (by decide : (0:ℤ) ≤ 5)]
      _ = |x - c*z| := by rw [hx, add_sub_cancel_right]
      _ ≤ |x| + |c*z| := abs_sub _ _
      _ ≤ _ := add_le_add_right he _
  rw [pow_succ] at he'
  rw [pow_succ, Nat.cast_add, Nat.cast_one]
  linarith

/-- At every exponent, the expansion exists. The integral residue in each
coordinate grows at most linearly in the denominator exponent when the
original translation vector is bounded. -/
theorem shortExpansion (n : ℕ) (x y : ℤ) :
    ∃ u v : ℤ, Expansion n x y u v ∧
      5^n * |u| ≤ |x| + 8 * n * 5^n ∧
      5^n * |v| ≤ |y| + 8 * n * 5^n := by
  induction n generalizing x y with
  | zero => exact ⟨x, y, .base x y, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨a, b, p, q, ha, hb, hx, hy⟩ := digitReduction n x y
    obtain ⟨u, v, prev, hu, hv⟩ := ih p q
    obtain ⟨hr, hi⟩ := absBounds (n+1)
    exact ⟨u, v, .step a b ha hb hx hy prev,
      nextBound n hx (by rw [abs_le]; omega) hr hu,
      nextBound n hy (by rw [abs_le]; omega) hi hv⟩

end WordDigits
