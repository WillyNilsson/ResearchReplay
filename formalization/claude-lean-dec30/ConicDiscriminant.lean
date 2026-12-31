import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# ConicDiscriminant

Polynomial identities behind the discriminant of the conic bundle
`u^2 + x u v + y z v^2 + β v w + γ w^2` (char. 2).

The variables `x y z` are arbitrary elements of a commutative ring `R` with `2 = 0`.
Taking `R` to be a polynomial ring makes these universal polynomial identities.
The `m` factors are indexed by `i < n` through a label function `a : ℕ → R`.

Not formalized: the geometric statements (smoothness of the total space,
transversality, integrality of components). Only the algebraic identities are proved.
-/

namespace ConicDiscriminant

open Finset

section Ring

variable {R : Type*} [CommRing R]

/-- `l_i = y + a_i z` -/
def l (y z c : R) : R := y + c * z

/-- `m_i = y + (a_i+1) z + a_i^4 x` -/
def mm (x y z c : R) : R := y + (c + 1) * z + c ^ 4 * x

/-- `m_i(0)`, i.e. `m_i` at `x = 0` -/
def m0 (y z c : R) : R := y + (c + 1) * z

/-- `f_i = l_i^4 + x^3 m_i` -/
def f (x y z c : R) : R := l y z c ^ 4 + x ^ 3 * mm x y z c

/-- `D = ∏ f_i` -/
def D (x y z : R) (a : ℕ → R) (n : ℕ) : R := ∏ i ∈ range n, f x y z (a i)

/-- `β = ∏ l_i^2` -/
def beta (y z : R) (a : ℕ → R) (n : ℕ) : R := ∏ i ∈ range n, l y z (a i) ^ 2

/-- `∏ l_i^4` -/
def P (y z : R) (a : ℕ → R) (n : ℕ) : R := ∏ i ∈ range n, l y z (a i) ^ 4

/-- The explicit cofactor `G` with `D + β^2 = x^3 G`. -/
def G (x y z : R) (a : ℕ → R) : ℕ → R
  | 0 => 0
  | n + 1 => G x y z a n * l y z (a n) ^ 4 + mm x y z (a n) * D x y z a n

/-- The leading term `∑_i m_i(0) ∏_{j ≠ i} l_j^4`. -/
def S (y z : R) (a : ℕ → R) (n : ℕ) : R :=
  ∑ i ∈ range n, m0 y z (a i) * ∏ j ∈ (range n).erase i, l y z (a j) ^ 4

/-- Explicit witness with `G = S + x W`. -/
def W (x y z : R) (a : ℕ → R) : ℕ → R
  | 0 => 0
  | n + 1 => W x y z a n * l y z (a n) ^ 4 + x ^ 2 * m0 y z (a n) * G x y z a n
      + (a n) ^ 4 * D x y z a n

/-- The conic form, with `γ = x G`. -/
def Q (x y z : R) (a : ℕ → R) (n : ℕ) (u v w : R) : R :=
  u ^ 2 + x * u * v + y * z * v ^ 2 + beta y z a n * v * w + x * G x y z a n * w ^ 2

theorem G_zero (x y z : R) (a : ℕ → R) : G x y z a 0 = 0 := rfl

theorem G_succ (x y z : R) (a : ℕ → R) (n : ℕ) :
    G x y z a (n + 1) = G x y z a n * l y z (a n) ^ 4 + mm x y z (a n) * D x y z a n := rfl

theorem W_zero (x y z : R) (a : ℕ → R) : W x y z a 0 = 0 := rfl

theorem W_succ (x y z : R) (a : ℕ → R) (n : ℕ) :
    W x y z a (n + 1) = W x y z a n * l y z (a n) ^ 4 + x ^ 2 * m0 y z (a n) * G x y z a n
      + (a n) ^ 4 * D x y z a n := rfl

theorem D_succ (x y z : R) (a : ℕ → R) (n : ℕ) :
    D x y z a (n + 1) = D x y z a n * f x y z (a n) := by
  unfold D
  exact Finset.prod_range_succ _ _

theorem P_succ (y z : R) (a : ℕ → R) (n : ℕ) :
    P y z a (n + 1) = P y z a n * l y z (a n) ^ 4 := by
  unfold P
  exact Finset.prod_range_succ _ _

theorem beta_sq (y z : R) (a : ℕ → R) (n : ℕ) : beta y z a n ^ 2 = P y z a n := by
  induction n with
  | zero => simp [beta, P]
  | succ n ih =>
    simp only [beta, P, Finset.prod_range_succ] at ih ⊢
    rw [← ih]
    ring

-- Scope: main discriminant identity `D + β^2 = x^3 G`, any commutative ring with `2 = 0`.
theorem main (h2 : (2 : R) = 0) (x y z : R) (a : ℕ → R) (n : ℕ) :
    D x y z a n + beta y z a n ^ 2 = x ^ 3 * G x y z a n := by
  rw [beta_sq]
  induction n with
  | zero =>
    rw [G_zero]
    simp only [D, P, Finset.prod_range_zero]
    linear_combination h2
  | succ n ih =>
    rw [D_succ, P_succ, G_succ]
    simp only [f]
    linear_combination (l y z (a n)) ^ 4 * ih

theorem S_succ (y z : R) (a : ℕ → R) (n : ℕ) :
    S y z a (n + 1) = S y z a n * l y z (a n) ^ 4 + m0 y z (a n) * P y z a n := by
  unfold S P
  rw [Finset.sum_range_succ, Finset.sum_mul]
  have hlast : (Finset.range (n + 1)).erase n = Finset.range n := by
    ext j
    simp only [Finset.mem_erase, Finset.mem_range]
    constructor <;> intro h <;> omega
  rw [hlast]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  have hset : (Finset.range (n + 1)).erase i = insert n ((Finset.range n).erase i) := by
    ext j
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_range]
    constructor <;> intro h <;> omega
  have hn : n ∉ (Finset.range n).erase i := by
    simp only [Finset.mem_erase, Finset.mem_range]
    omega
  rw [hset, Finset.prod_insert hn]
  ring

-- Scope: congruence `G ≡ ∑ m_i(0) ∏_{j≠i} l_j^4 (mod x)` with explicit witness `W`.
theorem G_eq (h2 : (2 : R) = 0) (x y z : R) (a : ℕ → R) (n : ℕ) :
    G x y z a n = S y z a n + x * W x y z a n := by
  induction n with
  | zero =>
    rw [G_zero, W_zero]
    simp only [S, Finset.sum_range_zero]
    ring
  | succ n ih =>
    rw [G_succ, W_succ, S_succ]
    have hD := main h2 x y z a n
    rw [beta_sq] at hD
    simp only [mm, m0]
    linear_combination (l y z (a n)) ^ 4 * ih + (y + (a n + 1) * z) * hD
      - (y + (a n + 1) * z) * P y z a n * h2

-- Scope: `G(0) = ∑ m_i(0) ∏_{j≠i} l_j^4` (value of `G` at `x = 0`).
theorem G_at_zero (h2 : (2 : R) = 0) (y z : R) (a : ℕ → R) (n : ℕ) :
    G 0 y z a n = S y z a n := by
  rw [G_eq h2 0 y z a n]
  ring

/-- The discriminant with `γ = x G` equals `x^2 γ + β^2 = D`. -/
theorem disc_eq (h2 : (2 : R) = 0) (x y z : R) (a : ℕ → R) (n : ℕ) :
    x ^ 2 * (x * G x y z a n) + beta y z a n ^ 2 = D x y z a n := by
  have hId := main h2 x y z a n
  linear_combination (-1 : R) * hId + beta y z a n ^ 2 * h2

-- Scope: on the chart `x = 1`, `u ↦ u + β w` removes `β v w`; the `w^2` coefficient is `D`.
theorem chart (h2 : (2 : R) = 0) (y z : R) (a : ℕ → R) (n : ℕ) (u v w : R) :
    Q 1 y z a n (u + beta y z a n * w) v w
      = u ^ 2 + u * v + y * z * v ^ 2 + D 1 y z a n * w ^ 2 := by
  have hId := main h2 1 y z a n
  unfold Q
  linear_combination (-w ^ 2) * hId
    + (beta y z a n ^ 2 * w ^ 2 + u * beta y z a n * w + beta y z a n * v * w) * h2

end Ring

section Field

variable {K : Type*} [Field K]

theorem leading_eval (h2 : (2 : K) = 0) (a : ℕ → K) (n k : ℕ) (hk : k < n) :
    S (a k) 1 a n = ∏ j ∈ (range n).erase k, (a k + a j) ^ 4 := by
  unfold S
  rw [Finset.sum_eq_single k]
  · have hm : m0 (a k) 1 (a k) = 1 := by
      unfold m0
      linear_combination (a k) * h2
    rw [hm, one_mul]
    apply Finset.prod_congr rfl
    intro j _
    unfold l
    ring
  · intro i _ hik
    have hmem : k ∈ (Finset.range n).erase i := by
      simp only [Finset.mem_erase, Finset.mem_range]
      omega
    have hz : l (a k) 1 (a k) ^ 4 = 0 := by
      have : l (a k) 1 (a k) = 0 := by
        unfold l
        linear_combination (a k) * h2
      rw [this]
      norm_num
    exact mul_eq_zero_of_right _ (Finset.prod_eq_zero hmem hz)
  · intro h
    exact absurd (Finset.mem_range.mpr hk) h

theorem leading_ne_zero (h2 : (2 : K) = 0) (a : ℕ → K) (n k : ℕ) (hk : k < n)
    (hinj : ∀ i j, i < n → j < n → a i = a j → i = j) :
    ∏ j ∈ (range n).erase k, (a k + a j) ^ 4 ≠ 0 := by
  rw [Finset.prod_ne_zero_iff]
  intro j hj
  rw [Finset.mem_erase, Finset.mem_range] at hj
  apply pow_ne_zero
  intro h
  have : a k = a j := by linear_combination h - a j * h2
  exact hj.1 (hinj j k hj.2 hk this.symm)

-- Scope: at `[0 : a_k : 1]` with distinct labels, `G(0) = ∏_{j≠k} (a_k+a_j)^4 ≠ 0`,
-- and the two partials `v^2`, `u v + G(0) w^2` vanish only when `v = w = 0`.
theorem infinity_criterion (h2 : (2 : K) = 0) (a : ℕ → K) (n k : ℕ) (hk : k < n)
    (hinj : ∀ i j, i < n → j < n → a i = a j → i = j) (u v w : K)
    (hv : v ^ 2 = 0) (h : u * v + G 0 (a k) 1 a n * w ^ 2 = 0) :
    G 0 (a k) 1 a n = ∏ j ∈ (range n).erase k, (a k + a j) ^ 4 ∧ v = 0 ∧ w = 0 := by
  rw [G_at_zero h2] at h ⊢
  refine ⟨leading_eval h2 a n k hk, ?_⟩
  have hv0 : v = 0 := mul_self_eq_zero.mp (by linear_combination hv)
  subst hv0
  refine ⟨rfl, ?_⟩
  have hc := leading_ne_zero h2 a n k hk hinj
  rw [← leading_eval h2 a n k hk] at hc
  have hw : S (a k) 1 a n * (w * w) = 0 := by linear_combination h
  rcases mul_eq_zero.mp hw with h' | h'
  · exact absurd h' hc
  · exact mul_self_eq_zero.mp h'

end Field

end ConicDiscriminant

#print axioms ConicDiscriminant.main
#print axioms ConicDiscriminant.G_eq
#print axioms ConicDiscriminant.G_at_zero
#print axioms ConicDiscriminant.disc_eq
#print axioms ConicDiscriminant.chart
#print axioms ConicDiscriminant.infinity_criterion
