import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Half-turn fixed pairs and the negative swap trace

Formalization of the combinatorial content of the end of the proof of
(invs) in `centre.tex`, lines 478–495. Positions are natural numbers
`0 ≤ p < N`. Rotation by `r` acts by `x ↦ (x + r) % N`.

The following are formalized:

1. An unordered pair `{p, q}` with `p < q < N` is preserved by a rotation
   `0 < r < N` iff `2r = N` and `q = p + r`.
2. With labels attached to positions, the rotation fixes the labelled pair iff
   it is such a half-turn pair and the two labels agree.
3. For even `N > 0` the half-turn-fixed pairs are parametrized by
   `p ↦ (p, p + N/2)`, `p < N/2`. So there are exactly `N/2` of them. This is
   the "N/2 pairs for each label" count. When all slots carry a given label `i`,
   these are exactly the pairs counted for that label.
4. The negative swap on the square index set `Fin d × Fin d` has trace `-d`.
   This trace is the sum of its diagonal coefficients.

The categorical and Koszul-sign identifications in the source text are not
formalized. Only the combinatorics and the trace computation are covered.
-/

namespace CentreHalfTurn

/-- Sum of two residues modulo `N`: either no wrap-around or exactly one. -/
lemma mod_add_cases {a b N : ℕ} (ha : a < N) (hb : b < N) :
    (a + b) % N = a + b ∨ (a + b) % N + N = a + b := by
  by_cases h : a + b < N
  · left
    exact Nat.mod_eq_of_lt h
  · right
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

/-- Scope: an unordered pair of positions `p < q < N` is preserved by the
rotation by `r` (with `0 < r < N`) iff the rotation is a half-turn
(`2r = N`) and the pair consists of opposite slots (`q = p + r`). -/
theorem pair_preserved_iff {N p q r : ℕ} (hpq : p < q) (hq : q < N)
    (hr0 : 0 < r) (hrN : r < N) :
    ({(p + r) % N, (q + r) % N} : Finset ℕ) = {p, q} ↔ 2 * r = N ∧ q = p + r := by
  constructor
  · intro h
    have hx : (p + r) % N ∈ ({p, q} : Finset ℕ) := by
      rw [← h]; exact Finset.mem_insert_self _ _
    have hy : (q + r) % N ∈ ({p, q} : Finset ℕ) := by
      rw [← h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hp : p ∈ ({(p + r) % N, (q + r) % N} : Finset ℕ) := by
      rw [h]; exact Finset.mem_insert_self _ _
    have hq' : q ∈ ({(p + r) % N, (q + r) % N} : Finset ℕ) := by
      rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hp hq'
    have c1 := mod_add_cases (by omega : p < N) hrN
    have c2 := mod_add_cases hq hrN
    omega
  · rintro ⟨h2, rfl⟩
    have e1 : (p + r) % N = p + r := Nat.mod_eq_of_lt (by omega)
    have e2 : (p + r + r) % N = p := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    rw [e1, e2]
    exact Finset.pair_comm _ _

/-- For a half-turn pair, the rotation fixes the labelled pair iff labels agree. -/
theorem labelled_fixed_iff {α : Type*} [DecidableEq α] (L : ℕ → α) {N p q r : ℕ}
    (hpq : p < q) (hq : q < N) (h2 : 2 * r = N) (hqr : q = p + r) :
    ({((p + r) % N, L p), ((q + r) % N, L q)} : Finset (ℕ × α))
        = {(p, L p), (q, L q)} ↔ L p = L q := by
  subst hqr
  have e1 : (p + r) % N = p + r := Nat.mod_eq_of_lt (by omega)
  have e2 : (p + r + r) % N = p := by
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  rw [e1, e2]
  constructor
  · intro h
    have hm : ((p + r, L p) : ℕ × α) ∈
        ({(p, L p), (p + r, L (p + r))} : Finset (ℕ × α)) := by
      rw [← h]; exact Finset.mem_insert_self _ _
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm
    rcases hm with ⟨h1, _⟩ | ⟨_, h3⟩
    · omega
    · exact h3
  · intro h
    rw [h]
    exact Finset.pair_comm _ _

/-- Scope: a rotation `0 < r < N` fixes the labelled pair at positions
`p < q < N` (labels `L p`, `L q` travel with their positions) iff it is a
half-turn exchanging opposite slots carrying equal labels. -/
theorem labelled_preserved_iff {α : Type*} [DecidableEq α] (L : ℕ → α)
    {N p q r : ℕ} (hpq : p < q) (hq : q < N) (hr0 : 0 < r) (hrN : r < N) :
    ({((p + r) % N, L p), ((q + r) % N, L q)} : Finset (ℕ × α))
        = {(p, L p), (q, L q)} ↔ 2 * r = N ∧ q = p + r ∧ L p = L q := by
  constructor
  · intro h
    have h' := congrArg (Finset.image Prod.fst) h
    rw [Finset.image_insert, Finset.image_singleton, Finset.image_insert,
      Finset.image_singleton] at h'
    dsimp only at h'
    obtain ⟨h2, hqr⟩ := (pair_preserved_iff hpq hq hr0 hrN).1 h'
    exact ⟨h2, hqr, (labelled_fixed_iff L hpq hq h2 hqr).1 h⟩
  · rintro ⟨h2, hqr, hl⟩
    exact (labelled_fixed_iff L hpq hq h2 hqr).2 hl

/-- Ordered position pairs `p < q < N` whose unordered pair is fixed by the
half-turn `x ↦ (x + N/2) % N`. -/
def halfTurnPairs (N : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range N) ×ˢ (Finset.range N)).filter
    (fun pq => pq.1 < pq.2 ∧
      ({(pq.1 + N / 2) % N, (pq.2 + N / 2) % N} : Finset ℕ) = {pq.1, pq.2})

/-- Scope: for even `N > 0` there are exactly `N/2` pairs fixed by the
half-turn, parametrized by `p ↦ (p, p + N/2)` with `p < N/2`. -/
theorem card_halfTurnPairs {N : ℕ} (hN : 0 < N) (hev : N % 2 = 0) :
    (halfTurnPairs N).card = N / 2 := by
  have key : halfTurnPairs N =
      (Finset.range (N / 2)).image (fun p => (p, p + N / 2)) := by
    ext ⟨p, q⟩
    simp only [halfTurnPairs, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨_, hq⟩, hpq, h⟩
      have hh := (pair_preserved_iff (r := N / 2) hpq hq (by omega) (by omega)).1 h
      refine ⟨p, ?_, rfl, ?_⟩ <;> omega
    · rintro ⟨a, ha, rfl, rfl⟩
      refine ⟨⟨by omega, by omega⟩, by omega, ?_⟩
      exact (pair_preserved_iff (r := N / 2) (by omega) (by omega)
        (by omega) (by omega)).2 ⟨by omega, rfl⟩
  have inj : Function.Injective (fun p : ℕ => (p, p + N / 2)) := by
    intro a b h
    exact congrArg Prod.fst h
  rw [key, Finset.card_image_of_injective _ inj, Finset.card_range]

/-- Matrix coefficients of the negative swap on `Fin d × Fin d`:
`(i,j) ↦ -(j,i)`. -/
def negSwap (d : ℕ) (x y : Fin d × Fin d) : ℤ :=
  if x = y.swap then -1 else 0

/-- Scope: the trace of the negative swap on the square index set of size `d`,
taken as the sum of diagonal coefficients, equals `-d`. -/
theorem negSwap_trace (d : ℕ) :
    ∑ x : Fin d × Fin d, negSwap d x x = -(d : ℤ) := by
  unfold negSwap
  rw [Fintype.sum_prod_type]
  have hrow : ∀ i : Fin d,
      ∑ j : Fin d, (if ((i, j) : Fin d × Fin d) = (i, j).swap then (-1 : ℤ) else 0)
        = -1 := by
    intro i
    rw [Finset.sum_eq_single i]
    · exact if_pos rfl
    · intro j _ hj
      rw [if_neg]
      intro h
      exact hj (congrArg Prod.fst h).symm
    · intro h
      exact absurd (Finset.mem_univ i) h
  rw [Finset.sum_congr rfl (fun i _ => hrow i)]
  simp

end CentreHalfTurn

#print axioms CentreHalfTurn.pair_preserved_iff
#print axioms CentreHalfTurn.labelled_preserved_iff
#print axioms CentreHalfTurn.card_halfTurnPairs
#print axioms CentreHalfTurn.negSwap_trace
