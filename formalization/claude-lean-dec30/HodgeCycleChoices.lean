import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# HodgeCycleChoices

The "two possible assignments" lemma from the manuscript (signs.tex): the edges of
a cycle each choose their left or right incident line. The resulting assignment is
admissible (injective) only for the all-left and the all-right choices. Therefore
the weighted sum over admissible choices is `∏ A + ∏ B`. This is a permanent-type
sum over an arbitrary commutative ring.
-/

namespace HodgeCycleChoices

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The target function: edge `i` goes to `i` (choice `false`) or `s i` (choice `true`). -/
def target (s : Equiv.Perm I) (c : I → Bool) : I → I :=
  fun i => if c i then s i else i

/-- For a single cycle `s` without fixed points, the target function is injective
iff the choice function is constant. -/
theorem injective_iff_const (s : Equiv.Perm I)
    (hcyc : ∀ i j, ∃ n : ℕ, ((⇑s)^[n]) i = j) (hfix : ∀ i, s i ≠ i)
    (c : I → Bool) :
    Function.Injective (target s c) ↔ ∀ i j, c i = c j := by
  constructor
  · intro hinj
    have step : ∀ i, c i = true → c (s i) = true := by
      intro i hi
      by_contra h
      rw [Bool.not_eq_true] at h
      apply hfix i
      apply hinj
      simp [target, hi, h]
    have iter : ∀ i, c i = true → ∀ n : ℕ, c ((⇑s)^[n] i) = true := by
      intro i hi n
      induction n with
      | zero => exact hi
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact step _ ih
    intro i j
    by_cases hi : c i = true
    · obtain ⟨n, hn⟩ := hcyc i j
      have := iter i hi n
      rw [hn] at this
      rw [hi, this]
    · by_cases hj : c j = true
      · obtain ⟨n, hn⟩ := hcyc j i
        have := iter j hj n
        rw [hn] at this
        exact absurd this hi
      · rw [Bool.not_eq_true] at hi hj
        rw [hi, hj]
  · intro hc a b hab
    have hb : c b = c a := hc b a
    unfold target at hab
    cases h : c a with
    | false => simpa [h, hb] using hab
    | true => simpa [h, hb] using hab

/-- Scope: main lemma. For a nonempty finite `I` and a single-cycle permutation `s`
with no fixed points, the sum of the weights `∏ (B i or A i)` over the choice
functions `c : I → Bool` with an injective target is `∏ A + ∏ B`. This holds in
any commutative ring. -/
theorem sum_selections {R : Type*} [CommRing R] [Nonempty I] (s : Equiv.Perm I)
    (hcyc : ∀ i j, ∃ n : ℕ, ((⇑s)^[n]) i = j) (hfix : ∀ i, s i ≠ i)
    (A B : I → R) :
    ∑ c ∈ Finset.univ.filter (fun c : I → Bool => Function.Injective (target s c)),
        ∏ i, (if c i then B i else A i)
      = (∏ i, A i) + ∏ i, B i := by
  have hset : Finset.univ.filter (fun c : I → Bool => Function.Injective (target s c))
      = {fun _ => false, fun _ => true} := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    rw [injective_iff_const s hcyc hfix c]
    constructor
    · intro hc
      obtain ⟨i0⟩ := ‹Nonempty I›
      cases h : c i0
      · left
        funext j
        rw [hc j i0, h]
      · right
        funext j
        rw [hc j i0, h]
    · rintro (rfl | rfl) <;> intro i j <;> rfl
  have hne : (fun _ : I => false) ≠ (fun _ => true) := by
    obtain ⟨i0⟩ := ‹Nonempty I›
    intro h
    exact Bool.false_ne_true (congrFun h i0)
  rw [hset, Finset.sum_pair hne]
  simp

#print axioms HodgeCycleChoices.injective_iff_const
#print axioms HodgeCycleChoices.sum_selections

end HodgeCycleChoices
