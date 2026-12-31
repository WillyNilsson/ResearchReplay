import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

/-!
# QuarticDeck

Exact label/dimension bookkeeping for the cyclic-cover reference spaces in
Sections 16 and 19–21.

A cyclic curve `y^N = ∏ (x - x_i)^{m_i}` is encoded by its full list of branch
exponents, including the exponent at infinity, so that the sum is `0 mod N`.
For a label `j` with `j * m_i ≢ 0 (mod N)` for every `i`, the
Chevalley–Weil formula gives the holomorphic dimension:
`h^{1,0}_j = (∑_i ((j * m_i) mod N)) / N - 1`.

This analytic formula is background and is *not* proved here. It is taken as
the definition `holDim`. Everything below is an exact finite computation with
it.

* Primitive labels are the units mod `N`. They are tested by the existence of
  an inverse, so no well-founded `gcd` appears.
* The primitive rank at `j` is `h_j + h_{-j}`.
* A holomorphic two-form of `P` at label `j` comes from
  `h_j(curve) * h_{lab j}(auxiliary)`.
-/

namespace QuarticDeck

/-- Sum of reduced residues `∑ (j * m_i mod N)`. -/
def resSum (N j : ℕ) (l : List ℕ) : ℕ := (l.map fun m => j * m % N).sum

/-- Holomorphic dimension at label `j`: `(sum of reduced residues)/N - 1`. -/
def holDim (N : ℕ) (l : List ℕ) (j : ℕ) : ℕ := resSum N j l / N - 1

/-- `j` is invertible mod `N`. -/
def isUnitMod (N j : ℕ) : Bool := (List.range N).any fun i => i * j % N == 1

/-- All primitive labels mod `N`. -/
def units (N : ℕ) : List ℕ := (List.range N).filter (isUnitMod N)

/-- Opposite label, used on the auxiliary line `v^N = t(t-1)`. -/
def oppLabel (N j : ℕ) : ℕ := (N - j) % N

/-- Primitive rank at label `j`: `h_j + h_{-j}`. -/
def primRank (N : ℕ) (l : List ℕ) (j : ℕ) : ℕ := holDim N l j + holDim N l (N - j)

/-- Holomorphic two-forms of the tensor product at label `j`. -/
def contrib (N : ℕ) (l1 : List ℕ) (N2 : ℕ) (l2 : List ℕ) (lab : ℕ → ℕ) (j : ℕ) : ℕ :=
  holDim N l1 j * holDim N2 l2 (lab j)

/-- Total count of holomorphic two-forms over all primitive labels. -/
def twoFormCount (N : ℕ) (l1 : List ℕ) (N2 : ℕ) (l2 : List ℕ) (lab : ℕ → ℕ) : ℕ :=
  ((units N).map (contrib N l1 N2 l2 lab)).sum

/-- The labels at which a holomorphic two-form occurs. -/
def occurrences (N : ℕ) (l1 : List ℕ) (N2 : ℕ) (l2 : List ℕ) (lab : ℕ → ℕ) : List ℕ :=
  (units N).filter fun j => decide (contrib N l1 N2 l2 lab j ≠ 0)

/-- `a^10 = f(x)` with `deg f = 6`: six simple roots, exponent 4 at infinity. -/
def curve10 : List ℕ := [1, 1, 1, 1, 1, 1, 4]
/-- `v^10 = t(t-1)`. -/
def line10 : List ℕ := [1, 1, 8]
/-- `a^8 = f(x)` with `deg f = 5`. -/
def curve8 : List ℕ := [1, 1, 1, 1, 1, 3]
/-- `v^8 = t(t-1)`. -/
def line8 : List ℕ := [1, 1, 6]
/-- `v^12 = u ∏ (u - a_i)^2`, exponents `(1,2,2,2,2,2,1)`. -/
def curve12 : List ℕ := [1, 2, 2, 2, 2, 2, 1]
/-- `E : y^2 = x^3 + 1` as `v^6 = t^5 (t-1)^4` (exponent 3 at infinity).
This model has genus 1 and an order-6 automorphism with a fixed point. The
exponents are chosen so that label 1 is the holomorphic one, as marked in
Section 20. -/
def ell6 : List ℕ := [5, 4, 3]
/-- `v^5 = t(t-1)` (Section 16). -/
def kondoLine : List ℕ := [1, 1, 3]

/-- Scope: Section 19, `N = 10`, `k = 6`. All primitive labels, complete
dimension lists, ranks `k - 1 = 5` and `1`, and the opposite-label pairing.
Exactly one holomorphic two-form occurs, at label 3. -/
theorem section19_N10 :
    curve10.sum % 10 = 0 ∧ line10.sum % 10 = 0 ∧
    units 10 = [1, 3, 7, 9] ∧
    (units 10).map (holDim 10 curve10) = [0, 1, 4, 5] ∧
    (units 10).map (holDim 10 line10) = [0, 0, 1, 1] ∧
    (∀ j ∈ units 10, primRank 10 curve10 j = 5) ∧
    (∀ j ∈ units 10, primRank 10 line10 j = 1) ∧
    twoFormCount 10 curve10 10 line10 (oppLabel 10) = 1 ∧
    occurrences 10 curve10 10 line10 (oppLabel 10) = [3] := by
  decide

/-- Scope: Section 19, `N = 8`, `k = 5`. Ranks are `k - 1 = 4` and `1`.
Exactly one holomorphic two-form occurs, at label 3. -/
theorem section19_N8 :
    curve8.sum % 8 = 0 ∧ line8.sum % 8 = 0 ∧
    units 8 = [1, 3, 5, 7] ∧
    (units 8).map (holDim 8 curve8) = [0, 1, 3, 4] ∧
    (units 8).map (holDim 8 line8) = [0, 0, 1, 1] ∧
    (∀ j ∈ units 8, primRank 8 curve8 j = 4) ∧
    (∀ j ∈ units 8, primRank 8 line8 j = 1) ∧
    twoFormCount 8 curve8 8 line8 (oppLabel 8) = 1 ∧
    occurrences 8 curve8 8 line8 (oppLabel 8) = [3] := by
  decide

/-- Scope: Section 20, `N = 12`. The curve has primitive rank 5, with
dimensions 0 and 1 at labels 1 and 7. Labels are restricted mod 6 to `H^1(E)`.
Exactly one holomorphic two-form occurs, at label 7. -/
theorem section20_N12 :
    curve12.sum % 12 = 0 ∧ ell6.sum % 6 = 0 ∧
    units 12 = [1, 5, 7, 11] ∧ units 6 = [1, 5] ∧
    (units 12).map (holDim 12 curve12) = [0, 4, 1, 5] ∧
    (units 6).map (holDim 6 ell6) = [1, 0] ∧
    (∀ j ∈ units 12, primRank 12 curve12 j = 5) ∧
    (∀ j ∈ units 6, primRank 6 ell6 j = 1) ∧
    twoFormCount 12 curve12 6 ell6 (fun j => j % 6) = 1 ∧
    occurrences 12 curve12 6 ell6 (fun j => j % 6) = [7] := by
  decide

theorem resSum_cons (N j m : ℕ) (l : List ℕ) :
    resSum N j (m :: l) = j * m % N + resSum N j l := by
  simp [resSum]

theorem resSum_lin5 (l : List ℕ) (j : ℕ) (h : ∀ m ∈ l, j * m < 5) :
    resSum 5 j l = j * l.sum := by
  induction l with
  | nil => simp [resSum]
  | cons m l ih =>
    rw [resSum_cons, List.sum_cons, Nat.mod_eq_of_lt (h m (by simp)),
      ih (fun x hx => h x (by simp [hx])), Nat.mul_add]

theorem resSum_pair5 (l : List ℕ) (j k : ℕ)
    (h : ∀ m ∈ l, j * m % 5 + k * m % 5 = 5) :
    resSum 5 j l + resSum 5 k l = 5 * l.length := by
  induction l with
  | nil => simp [resSum]
  | cons m l ih =>
    have h1 := h m (by simp)
    have h2 := ih (fun x hx => h x (by simp [hx]))
    rw [resSum_cons, resSum_cons, List.length_cons]
    omega

theorem pair5 (j m : ℕ) (hj1 : 1 ≤ j) (hj4 : j ≤ 4) (hm : m = 1 ∨ m = 2) :
    j * m % 5 + (5 - j) * m % 5 = 5 := by
  rcases hm with rfl | rfl <;> interval_cases j <;> rfl

theorem sum_le_two_len (l : List ℕ) (hl : ∀ m ∈ l, m = 1 ∨ m = 2) :
    l.sum ≤ 2 * l.length := by
  induction l with
  | nil => simp
  | cons m l ih =>
    rw [List.sum_cons, List.length_cons]
    have h1 := hl m (by simp)
    have h2 := ih (fun x hx => hl x (by simp [hx]))
    omega

/-- Scope: Section 16 (Kondō's double plane). Take any multiplicity data
`u^5 = ∏ (x - p_i)^{m_i}` with each `m_i ∈ {1,2}` and `∑ m_i = 5`, so that
there are `k = length` distinct marks. Then:
* the holomorphic dimensions at labels 1 and 2 are `0` and `1`;
* every primitive rank equals `k - 2`;
* paired with `v^5 = t(t-1)` by opposite labels, exactly one holomorphic
  two-form occurs, at label 2. -/
theorem section16_kondo (l : List ℕ) (hl : ∀ m ∈ l, m = 1 ∨ m = 2) (hs : l.sum = 5) :
    holDim 5 l 1 = 0 ∧ holDim 5 l 2 = 1 ∧
    (∀ j, 1 ≤ j → j ≤ 4 → primRank 5 l j = l.length - 2) ∧
    twoFormCount 5 l 5 kondoLine (oppLabel 5) = 1 ∧
    occurrences 5 l 5 kondoLine (oppLabel 5) = [2] := by
  have r1 : resSum 5 1 l = 5 := by
    rw [resSum_lin5 l 1 (fun m hm => by rcases hl m hm with rfl | rfl <;> norm_num), hs]
      <;> norm_num
  have r2 : resSum 5 2 l = 10 := by
    rw [resSum_lin5 l 2 (fun m hm => by rcases hl m hm with rfl | rfl <;> norm_num), hs]
      <;> norm_num
  have hlen : 5 ≤ 2 * l.length := hs ▸ sum_le_two_len l hl
  have p1 : resSum 5 1 l + resSum 5 4 l = 5 * l.length :=
    resSum_pair5 l 1 4 (fun m hm => pair5 1 m (by norm_num) (by norm_num) (hl m hm))
  have p2 : resSum 5 2 l + resSum 5 3 l = 5 * l.length :=
    resSum_pair5 l 2 3 (fun m hm => pair5 2 m (by norm_num) (by norm_num) (hl m hm))
  have e1 : holDim 5 l 1 = 0 := by
    unfold holDim
    rw [r1] <;> norm_num
  have e2 : holDim 5 l 2 = 1 := by
    unfold holDim
    rw [r2] <;> norm_num
  have hu : units 5 = [1, 2, 3, 4] := by decide
  have k1 : holDim 5 kondoLine 1 = 0 := by decide
  have k2 : holDim 5 kondoLine 2 = 0 := by decide
  have k3 : holDim 5 kondoLine 3 = 1 := by decide
  have k4 : holDim 5 kondoLine 4 = 1 := by decide
  refine ⟨e1, e2, ?_, ?_, ?_⟩
  · intro j hj1 hj4
    interval_cases j
    · show (resSum 5 1 l / 5 - 1) + (resSum 5 4 l / 5 - 1) = l.length - 2
      omega
    · show (resSum 5 2 l / 5 - 1) + (resSum 5 3 l / 5 - 1) = l.length - 2
      omega
    · show (resSum 5 3 l / 5 - 1) + (resSum 5 2 l / 5 - 1) = l.length - 2
      omega
    · show (resSum 5 4 l / 5 - 1) + (resSum 5 1 l / 5 - 1) = l.length - 2
      omega
  · unfold twoFormCount
    rw [hu]
    simp [contrib, oppLabel, e1, e2, k1, k2, k3, k4]
  · unfold occurrences
    rw [hu]
    simp [contrib, oppLabel, e1, e2, k1, k2, k3, k4]

end QuarticDeck

#print axioms QuarticDeck.section19_N10
#print axioms QuarticDeck.section19_N8
#print axioms QuarticDeck.section20_N12
#print axioms QuarticDeck.section16_kondo
