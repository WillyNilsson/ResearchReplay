import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# SevenCharacterMatch

This is the finite combinatorial core of the balancing step for CM sign
triples (seven.tex, around lines 640-650): "A pure weight tensor is
invariant precisely when every sign coordinate balances. Pair opposite
signs separately in the three coordinates."

There are finitely many slots `ι`. Each slot carries a sign triple
`s i : Fin 3 → Bool`, where `true` stands for `+` and `false` for `-`.
For each factor `k`, the following two conditions are equivalent:

* the number of `+` slots in factor `k` equals the number of `-` slots;
* there is a fixed-point-free involution `σ k` of the slots that exchanges
  opposite signs in factor `k`.

Such an involution is a perfect matching of the slots for the `k`-th
standard plane. Each slot is paired with a slot of opposite sign. This is
exactly the combinatorial datum used to form a product of standard
alternating tensors. No Hodge theory is used or formalized here.
-/

namespace SevenCharacterMatch

variable {ι : Type*} [Fintype ι]

/-- The involution built from an equivalence between the `true` slots and
the `false` slots of a sign function `p`. -/
noncomputable def matchOf (p : ι → Bool)
    (e : {i // p i = true} ≃ {i // p i = false}) (i : ι) : ι :=
  if h : p i = true then (e ⟨i, h⟩ : ι)
  else (e.symm ⟨i, by simpa using h⟩ : ι)

theorem matchOf_sign (p : ι → Bool)
    (e : {i // p i = true} ≃ {i // p i = false}) (i : ι) :
    p (matchOf p e i) = !p i := by
  by_cases hi : p i = true
  · rw [matchOf, dif_pos hi, hi]
    exact (e ⟨i, hi⟩).2
  · have hf : p i = false := by simpa using hi
    rw [matchOf, dif_neg hi, hf]
    exact (e.symm ⟨i, hf⟩).2

theorem matchOf_invol (p : ι → Bool)
    (e : {i // p i = true} ≃ {i // p i = false}) (i : ι) :
    matchOf p e (matchOf p e i) = i := by
  by_cases hi : p i = true
  · have h1 : matchOf p e i = (e ⟨i, hi⟩ : ι) := by rw [matchOf, dif_pos hi]
    have hj : p (e ⟨i, hi⟩ : ι) = false := (e ⟨i, hi⟩).2
    have hj' : ¬ p (e ⟨i, hi⟩ : ι) = true := by rw [hj]; decide
    have h2 : matchOf p e (e ⟨i, hi⟩ : ι)
        = (e.symm ⟨(e ⟨i, hi⟩ : ι), hj⟩ : ι) := by
      rw [matchOf, dif_neg hj']
    rw [h1, h2]
    have h3 : (⟨(e ⟨i, hi⟩ : ι), hj⟩ : {x // p x = false}) = e ⟨i, hi⟩ :=
      Subtype.ext rfl
    rw [h3, Equiv.symm_apply_apply]
  · have hf : p i = false := by simpa using hi
    have h1 : matchOf p e i = (e.symm ⟨i, hf⟩ : ι) := by
      rw [matchOf, dif_neg hi]
    have hj : p (e.symm ⟨i, hf⟩ : ι) = true := (e.symm ⟨i, hf⟩).2
    have h2 : matchOf p e (e.symm ⟨i, hf⟩ : ι)
        = (e ⟨(e.symm ⟨i, hf⟩ : ι), hj⟩ : ι) := by
      rw [matchOf, dif_pos hj]
    rw [h1, h2]
    have h3 : (⟨(e.symm ⟨i, hf⟩ : ι), hj⟩ : {x // p x = true})
        = e.symm ⟨i, hf⟩ := Subtype.ext rfl
    rw [h3, Equiv.apply_symm_apply]

/-- A sign-exchanging map has no fixed points. -/
theorem no_fixed_of_sign (p : ι → Bool) (σ : ι → ι)
    (hsign : ∀ i, p (σ i) = !p i) (i : ι) : σ i ≠ i := by
  intro h
  have := hsign i
  rw [h] at this
  generalize p i = b at this
  cases b <;> simp at this

/-- Single factor, forward direction. Equal counts give a matching
involution. -/
theorem exists_matching (p : ι → Bool)
    (h : Fintype.card {i // p i = true} = Fintype.card {i // p i = false}) :
    ∃ σ : ι → ι, (∀ i, σ (σ i) = i) ∧ (∀ i, σ i ≠ i) ∧
      (∀ i, p (σ i) = !p i) := by
  classical
  let e := Fintype.equivOfCardEq h
  refine ⟨matchOf p e, matchOf_invol p e, ?_, matchOf_sign p e⟩
  exact no_fixed_of_sign p (matchOf p e) (matchOf_sign p e)

/-- Perfect matching viewpoint. A sign-exchanging involution yields a
bijection between the `+` slots and the `-` slots. -/
def matchingEquiv (p : ι → Bool) (σ : ι → ι) (hinv : ∀ i, σ (σ i) = i)
    (hsign : ∀ i, p (σ i) = !p i) :
    {i // p i = true} ≃ {i // p i = false} where
  toFun x := ⟨σ x.1, by simp [hsign x.1, x.2]⟩
  invFun y := ⟨σ y.1, by simp [hsign y.1, y.2]⟩
  left_inv x := Subtype.ext (hinv x.1)
  right_inv y := Subtype.ext (hinv y.1)

/-- Single factor, converse direction. -/
theorem card_eq_of_matching (p : ι → Bool) (σ : ι → ι)
    (hinv : ∀ i, σ (σ i) = i) (hsign : ∀ i, p (σ i) = !p i) :
    Fintype.card {i // p i = true} = Fintype.card {i // p i = false} :=
  Fintype.card_congr (matchingEquiv p σ hinv hsign)

/- Scope: the main theorem. For any finite slot set `ι` and sign triples
`s : ι → Fin 3 → Bool`, the signs balance separately in each of the three
factors if and only if there are three fixed-point-free involutions `σ k`.
Each `σ k` exchanges opposite signs in factor `k`, so it is a perfect
matching of the slots for the `k`-th standard plane. -/
theorem balanced_iff_matchings (s : ι → Fin 3 → Bool) :
    (∀ k : Fin 3, Fintype.card {i // s i k = true}
        = Fintype.card {i // s i k = false}) ↔
    ∃ σ : Fin 3 → ι → ι, ∀ k : Fin 3,
      (∀ i, σ k (σ k i) = i) ∧ (∀ i, σ k i ≠ i) ∧
        (∀ i, s (σ k i) k = !s i k) := by
  constructor
  · intro h
    choose σ hσ using fun k : Fin 3 => exists_matching (fun i => s i k) (h k)
    exact ⟨σ, hσ⟩
  · rintro ⟨σ, hσ⟩ k
    exact card_eq_of_matching (fun i => s i k) (σ k) (hσ k).1 (hσ k).2.2

end SevenCharacterMatch

#print axioms SevenCharacterMatch.balanced_iff_matchings
