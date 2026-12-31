import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# SerreBalanced

Generic-point balancing lemma (cf. serre.tex, lines 411–415).

We work over a field `K` of characteristic zero. Vectors are functions `I → K`,
and the 2×2 minors of `u ∧ v` are `wedge u v i j = u i * v j - u j * v i`.

Suppose `x d : α → I → K` satisfy `(d a) ∧ (x b) = (x a) ∧ (d b)` for all
`a b`, and some pair `x a0, x b0` has a nonzero minor. Then a single scalar
`c` gives `d a = c • x a` for every `a`.

No surjectivity or linearity of the family is assumed. The cases where
`x a = 0`, or where `x a` is collinear with `x a0` or `x b0`, are covered.
-/

namespace SerreBalanced

variable {K : Type*} [Field K]

/-- The `(i,j)` minor of `u ∧ v`. -/
def wedge {I : Type*} (u v : I → K) (i j : I) : K := u i * v j - u j * v i

/-- If `w ∧ u = 0` on the relevant minors, the minor of `w ∧ v` vanishes at
`(i0,j0)`, and `w ∧ u = 0` at `(j0,i)`, then `w i` times the `(i0,j0)` minor
of `u ∧ v` is zero. -/
lemma lemA {I : Type*} (w u v : I → K) (i i0 j0 : I)
    (h1 : w i * u i0 = w i0 * u i) (h2 : w i0 * v j0 = w j0 * v i0)
    (h3 : w j0 * u i = w i * u j0) :
    w i * (u i0 * v j0 - u j0 * v i0) = 0 := by
  linear_combination (v j0) * h1 + u i * h2 + v i0 * h3

/-- If `w ∧ p = 0` on the minors `(i,i0)` and `(i,j0)`, then `w` is
proportional to `p` with an explicit coefficient. -/
lemma lemB {I : Type*} (w p q : I → K) (i i0 j0 : I)
    (h1 : w i * p i0 = w i0 * p i) (h2 : w i * p j0 = w j0 * p i) :
    w i * (p i0 * q j0 - p j0 * q i0) = p i * (w i0 * q j0 - w j0 * q i0) := by
  linear_combination q j0 * h1 - q i0 * h2

/-- Key identity used for an arbitrary family member `a` against a base
member `b` with `d b · M = x b · N`. -/
lemma lemC {α I : Type*} (x d : α → I → K) (M N : K)
    (hb' : ∀ a b i j, d a i * x b j - d a j * x b i = x a i * d b j - x a j * d b i)
    (a b : α) (hb : ∀ k, d b k * M = x b k * N) (k l : I) :
    (d a k * M - x a k * N) * x b l = (d a l * M - x a l * N) * x b k := by
  linear_combination M * hb' a b k l + x a k * hb l - x a l * hb k

/-- Scope: the generic-point balancing lemma, in full generality as stated in
the task. Field `K` of characteristic zero, arbitrary index types `α` and `I`,
and all 2×2 minor identities `(d a) ∧ (x b) = (x a) ∧ (d b)`. If some pair
`x a0, x b0` has a nonzero minor, a single scalar `c` satisfies
`d a i = c * x a i` for every `a` and every `i`. -/
theorem balanced_scalar [CharZero K] {α I : Type*} (x d : α → I → K)
    (hbal : ∀ a b i j, wedge (d a) (x b) i j = wedge (x a) (d b) i j)
    (hgen : ∃ a b i j, wedge (x a) (x b) i j ≠ 0) :
    ∃ c : K, ∀ a i, d a i = c * x a i := by
  have hb' : ∀ a b i j,
      d a i * x b j - d a j * x b i = x a i * d b j - x a j * d b i := by
    intro a b i j
    exact hbal a b i j
  obtain ⟨a0, b0, i0, j0, hM⟩ := hgen
  change x a0 i0 * x b0 j0 - x a0 j0 * x b0 i0 ≠ 0 at hM
  -- Diagonal case: `d a ∧ x a = 0`.
  have S : ∀ a i k, d a i * x a k = d a k * x a i := by
    intro a i k
    have h := hb' a a i k
    have h2 : (2 : K) * (d a i * x a k - d a k * x a i) = 0 := by
      linear_combination h
    have h3 := (mul_eq_zero.mp h2).resolve_left two_ne_zero
    linear_combination h3
  obtain ⟨M, hMdef⟩ : ∃ M : K, M = x a0 i0 * x b0 j0 - x a0 j0 * x b0 i0 := ⟨_, rfl⟩
  obtain ⟨N, hNdef⟩ : ∃ N : K, N = d a0 i0 * x b0 j0 - d a0 j0 * x b0 i0 := ⟨_, rfl⟩
  have hMne : M ≠ 0 := by rw [hMdef]; exact hM
  have hA0 : ∀ i, d a0 i * M = x a0 i * N := by
    intro i
    rw [hMdef, hNdef]
    exact lemB (d a0) (x a0) (x b0) i i0 j0 (S a0 i i0) (S a0 i j0)
  have hB0 : ∀ i, d b0 i * M = x b0 i * N := by
    intro i
    have hL := lemB (d b0) (x b0) (x a0) i i0 j0 (S b0 i i0) (S b0 i j0)
    have H := hb' a0 b0 i0 j0
    rw [hMdef, hNdef]
    linear_combination (-1 : K) * hL - x b0 i * H
  refine ⟨N / M, ?_⟩
  intro a i
  have h1 := lemC x d M N hb' a a0 hA0 i i0
  have h2 := lemC x d M N hb' a b0 hB0 i0 j0
  have h3 := lemC x d M N hb' a a0 hA0 j0 i
  have hz : (d a i * M - x a i * N) *
      (x a0 i0 * x b0 j0 - x a0 j0 * x b0 i0) = 0 :=
    lemA (fun k => d a k * M - x a k * N) (x a0) (x b0) i i0 j0 h1 h2 h3
  have hz' : d a i * M - x a i * N = 0 := (mul_eq_zero.mp hz).resolve_right hM
  rw [div_mul_eq_mul_div, eq_div_iff hMne]
  linear_combination hz'

end SerreBalanced

#print axioms SerreBalanced.balanced_scalar
