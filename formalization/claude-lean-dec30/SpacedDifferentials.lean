import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# SpacedDifferentials

Arithmetic content of Section 2 ("A pencil for all multiples of three"),
with `m = 3n`, `n ≥ 2` and `1 ≤ j < 3n`. No geometry is formalized.

We count the exponents `b ≥ 0` of monomials `x^b` satisfying the
order cutoffs at infinity:
* `D n j` : `n*(b+1) + 1 ≤ 3n - j`  (holomorphic forms, `U_0`)
* `D' n j`: `n*(b+1) ≤ 3n - j`      (forms with poles along `T`, `U_1`)

The sets are encoded as filters of `range (3n)`. The lemmas `mem_D` and
`mem_D'` show that this bound loses nothing: every `b` satisfying the
cutoff already lies in `range (3n)`.
-/

namespace SpacedDifferentials

/-- Exponents `b` with `n*(b+1)+1 ≤ 3n-j`. -/
def D (n j : ℕ) : Finset ℕ :=
  (Finset.range (3 * n)).filter (fun b => n * (b + 1) + 1 ≤ 3 * n - j)

/-- Exponents `b` with `n*(b+1) ≤ 3n-j`. -/
def D' (n j : ℕ) : Finset ℕ :=
  (Finset.range (3 * n)).filter (fun b => n * (b + 1) ≤ 3 * n - j)

def d (n j : ℕ) : ℕ := (D n j).card

def d' (n j : ℕ) : ℕ := (D' n j).card

lemma mem_D {n j b : ℕ} (hn : 1 ≤ n) :
    b ∈ D n j ↔ n * (b + 1) + 1 ≤ 3 * n - j := by
  unfold D
  rw [Finset.mem_filter, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    by_contra hb
    push_neg at hb
    have hsub : 3 * n - j ≤ 3 * n := Nat.sub_le _ _
    have h3 : n * (3 * n + 1) ≤ n * (b + 1) := Nat.mul_le_mul_left n (by omega)
    generalize 3 * n - j = s at h hsub
    nlinarith

lemma mem_D' {n j b : ℕ} (hn : 1 ≤ n) :
    b ∈ D' n j ↔ n * (b + 1) ≤ 3 * n - j := by
  unfold D'
  rw [Finset.mem_filter, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    by_contra hb
    push_neg at hb
    have hsub : 3 * n - j ≤ 3 * n := Nat.sub_le _ _
    have h3 : n * (3 * n + 1) ≤ n * (b + 1) := Nat.mul_le_mul_left n (by omega)
    generalize 3 * n - j = s at h hsub
    nlinarith

lemma card_count (n M N : ℕ) (p : ℕ → Prop) [DecidablePred p] (hn : 0 < n)
    (hM : M / n ≤ N) (hp : ∀ b, p b ↔ n * (b + 1) ≤ M) :
    ((Finset.range N).filter p).card = M / n := by
  have hs : (Finset.range N).filter p = Finset.range (M / n) := by
    ext b
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_range, hp b]
    constructor
    · rintro ⟨_, h⟩
      have h' : (b + 1) * n ≤ M := by rw [mul_comm]; exact h
      have := (Nat.le_div_iff_mul_le hn).2 h'
      omega
    · intro h
      have h1 : b + 1 ≤ M / n := by omega
      have h2 := (Nat.le_div_iff_mul_le hn).1 h1
      refine ⟨by omega, ?_⟩
      rw [mul_comm]; exact h2
  rw [hs, Finset.card_range]

lemma div_eq_of {m n q : ℕ} (hn : 0 < n) (h1 : q * n ≤ m) (h2 : m < q * n + n) :
    m / n = q := by
  have a := (Nat.le_div_iff_mul_le hn).2 h1
  have h2' : m < (q + 1) * n := by rw [add_mul, one_mul]; exact h2
  have b := (Nat.div_lt_iff_lt_mul hn).2 h2'
  omega

/-- Floor formula `d_j = ⌊(3n-j-1)/n⌋`. -/
theorem d_eq {n j : ℕ} (hn : 2 ≤ n) (_hj1 : 1 ≤ j) (_hj : j < 3 * n) :
    d n j = (3 * n - j - 1) / n := by
  unfold d D
  apply card_count n (3 * n - j - 1) (3 * n) _ (by omega)
  · exact le_trans (Nat.div_le_self _ _) (by omega)
  · intro b
    generalize n * (b + 1) = t
    omega

/-- Floor formula `d'_j = ⌊(3n-j)/n⌋`. -/
theorem d'_eq {n j : ℕ} (hn : 2 ≤ n) (_hj1 : 1 ≤ j) (_hj : j < 3 * n) :
    d' n j = (3 * n - j) / n := by
  unfold d' D'
  apply card_count n (3 * n - j) (3 * n) _ (by omega)
  · exact le_trans (Nat.div_le_self _ _) (by omega)
  · intro b
    exact Iff.rfl

/-- Three-region formula for `d`: 2 on `[1,n)`, 1 on `[n,2n)`, 0 on `[2n,3n)`. -/
theorem d_region {n j : ℕ} (hn : 2 ≤ n) (hj1 : 1 ≤ j) (hj : j < 3 * n) :
    d n j = if j < n then 2 else if j < 2 * n then 1 else 0 := by
  rw [d_eq hn hj1 hj]
  have hpos : 0 < n := by omega
  split_ifs with h1 h2
  · apply div_eq_of hpos <;> omega
  · apply div_eq_of hpos <;> omega
  · apply div_eq_of hpos <;> omega

/-- Three-region formula for `d'`: 2 on `[1,n]`, 1 on `(n,2n]`, 0 on `(2n,3n)`. -/
theorem d'_region {n j : ℕ} (hn : 2 ≤ n) (hj1 : 1 ≤ j) (hj : j < 3 * n) :
    d' n j = if j ≤ n then 2 else if j ≤ 2 * n then 1 else 0 := by
  rw [d'_eq hn hj1 hj]
  have hpos : 0 < n := by omega
  split_ifs with h1 h2
  · apply div_eq_of hpos <;> omega
  · apply div_eq_of hpos <;> omega
  · apply div_eq_of hpos <;> omega

/-- Dimension count `d_j + d_{3n-j}`: equals 1 at `j = n, 2n`, and 2 otherwise. -/
theorem dim_sum {n j : ℕ} (hn : 2 ≤ n) (hj1 : 1 ≤ j) (hj : j < 3 * n) :
    d n j + d n (3 * n - j) = if j = n ∨ j = 2 * n then 1 else 2 := by
  rw [d_region hn hj1 hj, d_region hn (by omega) (by omega)]
  split_ifs <;> omega

/-- Companion count for `d'`: `d'_j + d'_{3n-j}` is 3 at `j = n, 2n`, else 2. -/
theorem dim_sum' {n j : ℕ} (hn : 2 ≤ n) (hj1 : 1 ≤ j) (hj : j < 3 * n) :
    d' n j + d' n (3 * n - j) = if j = n ∨ j = 2 * n then 3 else 2 := by
  rw [d'_region hn hj1 hj, d'_region hn (by omega) (by omega)]
  split_ifs <;> omega

end SpacedDifferentials

-- Scope: floor formula for the count of b ≥ 0 with n(b+1)+1 ≤ 3n-j.
#print axioms SpacedDifferentials.d_eq
-- Scope: floor formula for the count of b ≥ 0 with n(b+1) ≤ 3n-j.
#print axioms SpacedDifferentials.d'_eq
-- Scope: three-region formula for d.
#print axioms SpacedDifferentials.d_region
-- Scope: three-region formula for d'.
#print axioms SpacedDifferentials.d'_region
-- Scope: d_j + d_{3n-j} = 2 away from n, 2n and 1 at n, 2n.
#print axioms SpacedDifferentials.dim_sum
-- Scope: companion count d'_j + d'_{3n-j}.
#print axioms SpacedDifferentials.dim_sum'
