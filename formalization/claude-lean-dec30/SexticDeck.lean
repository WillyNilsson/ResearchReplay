import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# SexticDeck: primitive Hodge dimensions for N = 14 and N = 9

Integer-residue model of the draft's computation.

* `A` is the cyclic cover with branch exponents `(1,1,1,1,10)` for `N = 14`
  and `(1,1,1,1,5)` for `N = 9`.
* `B` has exponents `(l, 1, N-l-1)`. The draft's displayed forms
  (`t^4 dt/v^9` for `N = 14` and `t dt/v^5` for `N = 9`) force
  `l = 7` and `l = 3`. This is checked below in `l_forced14` and `l_forced9`.

The holomorphic dimension at a primitive label `j` is `Σ {j a_i / N} - 1`.
It is computed exactly as `(Σ (j a_i mod N)) / N - 1`, and the
numerator is checked to be divisible by `N`.

Background taken as a precise hypothesis and not formalized: the identification
of `H^{1,0}` eigenspaces with monomial forms whose orders are positive at the
branch points. This is the standard adjunction / order description quoted in
the draft. We formalize the combinatorial counts and prove that they equal
the residue formula.

Also not formalized: the `W` dimensions `(1,0,2)` and `(1,2,0)` of Section 6.
These come from the external lists of reference M. Only the relabelling
`v ↦ 5v` (mod 14) and `v ↦ 4v` (mod 9) is verified, and the residue dimensions
are transported along it.
-/

namespace SexticDeck

/-- `N · Σ_i {j a_i / N}` as a natural number. -/
def fracNum (N j : ℕ) (as : List ℕ) : ℕ := (as.map (fun a => j * a % N)).sum

/-- Holomorphic dimension `Σ {j a_i/N} - 1`. -/
def hdim (N j : ℕ) (as : List ℕ) : ℤ := ((fracNum N j as / N : ℕ) : ℤ) - 1

def expA14 : List ℕ := [1, 1, 1, 1, 10]
def expA9 : List ℕ := [1, 1, 1, 1, 5]
def expB (N l : ℕ) : List ℕ := [l, 1, N - l - 1]

def prim14 : List ℕ := [1, 3, 5, 9, 11, 13]
def prim9 : List ℕ := [1, 2, 4, 5, 7, 8]

theorem prim14_spec : ∀ j ∈ List.range 14, (Nat.gcd j 14 = 1 ↔ j ∈ prim14) := by
  decide

theorem prim9_spec : ∀ j ∈ List.range 9, (Nat.gcd j 9 = 1 ↔ j ∈ prim9) := by
  decide

/-- Every inertia character is nontrivial at primitive labels. -/
theorem inertia_nontrivial :
    (∀ j ∈ prim14, ∀ a ∈ expA14, j * a % 14 ≠ 0) ∧
    (∀ j ∈ prim14, ∀ a ∈ expB 14 7, j * a % 14 ≠ 0) ∧
    (∀ j ∈ prim9, ∀ a ∈ expA9, j * a % 9 ≠ 0) ∧
    (∀ j ∈ prim9, ∀ a ∈ expB 9 3, j * a % 9 ≠ 0) := by
  decide

/-- The fractional sums are integers, so the residue formula is exact. -/
theorem fracNum_divisible :
    (∀ j ∈ prim14, fracNum 14 j expA14 % 14 = 0) ∧
    (∀ j ∈ prim14, fracNum 14 j (expB 14 7) % 14 = 0) ∧
    (∀ j ∈ prim9, fracNum 9 j expA9 % 9 = 0) ∧
    (∀ j ∈ prim9, fracNum 9 j (expB 9 3) % 9 = 0) := by
  decide

/-- Scope: the table of the draft. It gives `dim H^{1,0}(A)_j` and
`dim H^{1,0}(B)_{-j}` for `j = (1,3,5)` at `N = 14` and `j = (1,2,4)` at `N = 9`,
computed from integer residues. -/
theorem hodge_table :
    [1, 3, 5].map (fun j => hdim 14 j expA14) = [0, 0, 1] ∧
    [1, 3, 5].map (fun j => hdim 14 (14 - j) (expB 14 7)) = [1, 1, 1] ∧
    [1, 2, 4].map (fun j => hdim 9 j expA9) = [0, 0, 1] ∧
    [1, 2, 4].map (fun j => hdim 9 (9 - j) (expB 9 3)) = [1, 1, 1] := by
  decide

/-! ### Second proof: counting monomials by positive-order inequalities -/

/-- Monomials `x^k dx / a^j` with `0 ≤ k < 4` and `4j > N(k+1)`
(positive order at infinity). -/
def countA (N j : ℕ) : ℕ :=
  ((List.range 4).filter (fun k => decide (N * (k + 1) < 4 * j))).length

/-- Monomials `t^k dt / v^{N-j}` with `0 ≤ k < 10`.
The numerators `N(k+1) - l(N-j)` (at zero) and `(l+1)(N-j) - N(k+1)` (at infinity)
must be positive. The gcd denominators are positive, so they do not affect signs. -/
def countB (N l j : ℕ) : ℕ :=
  ((List.range 10).filter (fun k =>
    decide (l * (N - j) < N * (k + 1) ∧ N * (k + 1) < (l + 1) * (N - j)))).length

/-- Scope: the monomial counts agree with the residue dimensions at every
primitive label, for both curves and both `N`. -/
theorem counts_eq_residues :
    (∀ j ∈ prim14, (countA 14 j : ℤ) = hdim 14 j expA14) ∧
    (∀ j ∈ prim14, (countB 14 7 j : ℤ) = hdim 14 (14 - j) (expB 14 7)) ∧
    (∀ j ∈ prim9, (countA 9 j : ℤ) = hdim 9 j expA9) ∧
    (∀ j ∈ prim9, (countB 9 3 j : ℤ) = hdim 9 (9 - j) (expB 9 3)) := by
  decide

/-- Scope: larger `k` never contributes on `A` for `j < N`. -/
theorem A_large_k (N j k : ℕ) (hj : j < N) (hk : 4 ≤ k) : ¬ (N * (k + 1) < 4 * j) := by
  intro h
  have h1 : N * 4 ≤ N * k := Nat.mul_le_mul le_rfl hk
  nlinarith [h1, h, hj]

/-- Scope: on `B`, positivity at infinity with exponent `< N` forces `k < l`.
Since `l = 7` or `l = 3`, the window `0 ≤ k < 10` is complete. -/
theorem B_large_k (N l jj k : ℕ) (hj : jj < N) (h : N * (k + 1) < (l + 1) * jj) :
    k < l := by
  have h2 : (l + 1) * jj ≤ (l + 1) * N := Nat.mul_le_mul le_rfl hj.le
  have h3 : N * (k + 1) < N * (l + 1) := by
    calc N * (k + 1) < (l + 1) * jj := h
      _ ≤ (l + 1) * N := h2
      _ = N * (l + 1) := Nat.mul_comm _ _
  by_contra hc
  have h4 : l + 1 ≤ k + 1 := by omega
  have h5 : N * (l + 1) ≤ N * (k + 1) := Nat.mul_le_mul le_rfl h4
  omega

/-- The displayed forms force `l`. -/
theorem l_forced14 : ∀ l ∈ List.range 13,
    (l * 9 < 14 * 5 ∧ 14 * 5 < (l + 1) * 9 ↔ l = 7) := by decide

theorem l_forced9 : ∀ l ∈ List.range 8,
    (l * 5 < 9 * 2 ∧ 9 * 2 < (l + 1) * 5 ↔ l = 3) := by decide

/-- The exact orders plus one of the displayed forms are positive.
Each value is 1 or 2. -/
theorem displayed_orders :
    ((14 * (4 + 1) - 7 * 9 : ℤ) / (Nat.gcd 14 7 : ℤ) = 1) ∧
    ((8 * 9 - 14 * (4 + 1) : ℤ) / (Nat.gcd 14 8 : ℤ) = 1) ∧
    ((9 * (1 + 1) - 3 * 5 : ℤ) / (Nat.gcd 9 3 : ℤ) = 1) ∧
    ((4 * 5 - 9 * (1 + 1) : ℤ) / (Nat.gcd 9 4 : ℤ) = 2) ∧
    (14 * (0 + 1) < 4 * 5) ∧ (9 * (0 + 1) < 4 * 4) := by
  decide

/-! ### Marking change of Section 6 -/

/-- Scope: `v ↦ 5v` (mod 14) and `v ↦ 4v` (mod 9) permute the primitive labels,
with inverses `3·` and `7·`. The residue dimensions of `A` transported along
the change are also computed. -/
theorem marking_change :
    (∀ v ∈ prim14, 5 * v % 14 ∈ prim14 ∧ 3 * (5 * v % 14) % 14 = v) ∧
    (∀ v ∈ prim9, 4 * v % 9 ∈ prim9 ∧ 7 * (4 * v % 9) % 9 = v) ∧
    prim14.map (fun v => hdim 14 (5 * v % 14) expA14) = [1, 0, 3, 0, 3, 2] ∧
    prim9.map (fun v => hdim 9 (4 * v % 9) expA9) = [1, 3, 3, 0, 0, 2] := by
  decide

theorem hodge_dimensions :
    [1, 3, 5].map (fun j => hdim 14 j expA14) = [0, 0, 1] ∧
    [1, 3, 5].map (fun j => hdim 14 (14 - j) (expB 14 7)) = [1, 1, 1] ∧
    [1, 2, 4].map (fun j => hdim 9 j expA9) = [0, 0, 1] ∧
    [1, 2, 4].map (fun j => hdim 9 (9 - j) (expB 9 3)) = [1, 1, 1] ∧
    (∀ j ∈ prim14, (countA 14 j : ℤ) = hdim 14 j expA14) ∧
    (∀ j ∈ prim14, (countB 14 7 j : ℤ) = hdim 14 (14 - j) (expB 14 7)) ∧
    (∀ j ∈ prim9, (countA 9 j : ℤ) = hdim 9 j expA9) ∧
    (∀ j ∈ prim9, (countB 9 3 j : ℤ) = hdim 9 (9 - j) (expB 9 3)) :=
  ⟨hodge_table.1, hodge_table.2.1, hodge_table.2.2.1, hodge_table.2.2.2,
   counts_eq_residues.1, counts_eq_residues.2.1, counts_eq_residues.2.2.1,
   counts_eq_residues.2.2.2⟩

end SexticDeck

#print axioms SexticDeck.hodge_table
#print axioms SexticDeck.counts_eq_residues
#print axioms SexticDeck.A_large_k
#print axioms SexticDeck.B_large_k
#print axioms SexticDeck.marking_change
#print axioms SexticDeck.hodge_dimensions
