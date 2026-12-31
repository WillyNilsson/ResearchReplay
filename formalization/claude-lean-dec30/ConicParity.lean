import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# ConicParity

Linear algebra over `F₂ = ZMod 2` behind the groups
`B_I = F₂^I / ⟨1⟩` and `B_I^∨ = ker (∑ : F₂^I → F₂)` from the manuscript.
`I` is an arbitrary finite type, possibly empty.  The pairing is the dot product.
-/

namespace ConicParity

open Finset

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Dot product on `I → F₂`. -/
def dot (v w : I → ZMod 2) : ZMod 2 := ∑ k, v k * w k

/-- Standard basis vector `e_i`. -/
def e (i : I) : I → ZMod 2 := fun k => if k = i then 1 else 0

/-- Pair vector `e_i + e_j`. -/
def pair (i j : I) : I → ZMod 2 := e i + e j

lemma sum_e (i : I) : ∑ k, e i k = 1 := by
  simp [e]

lemma pair_even (i j : I) : ∑ k, pair i j k = 0 := by
  simp only [pair, Pi.add_apply, Finset.sum_add_distrib, sum_e]
  decide

lemma dot_add_right (v w₁ w₂ : I → ZMod 2) :
    dot v (w₁ + w₂) = dot v w₁ + dot v w₂ := by
  simp only [dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma dot_e (v : I → ZMod 2) (i : I) : dot v (e i) = v i := by
  simp [dot, e]

lemma e_dot (i : I) (w : I → ZMod 2) : dot (e i) w = w i := by
  simp [dot, e]

lemma dot_pair (v : I → ZMod 2) (i j : I) : dot v (pair i j) = v i + v j := by
  simp only [pair, dot_add_right, dot_e]

lemma zmod2_eq_of_add (a b : ZMod 2) (h : a + b = 0) : b = a := by
  revert a b
  decide

lemma zmod2_add_of_ne (a b : ZMod 2) (h : a ≠ b) : a + b = 1 := by
  revert a b
  decide

-- Scope: the annihilator of the even vectors (sum zero) is exactly the constants.
theorem annihilator_even_eq_const (v : I → ZMod 2) :
    (∀ w : I → ZMod 2, (∑ k, w k) = 0 → dot v w = 0) ↔ ∃ c : ZMod 2, ∀ i, v i = c := by
  constructor
  · intro H
    rcases isEmpty_or_nonempty I with hI | ⟨⟨i₀⟩⟩
    · exact ⟨0, fun i => isEmptyElim i⟩
    · refine ⟨v i₀, fun i => ?_⟩
      have h := H (pair i₀ i) (pair_even i₀ i)
      rw [dot_pair] at h
      exact zmod2_eq_of_add _ _ h
  · rintro ⟨c, hc⟩ w hw
    simp only [dot, hc]
    rw [← Finset.mul_sum, hw, mul_zero]

-- Scope: the annihilator of the constants is exactly the even vectors.
theorem annihilator_const_eq_even (v : I → ZMod 2) :
    (∀ c : ZMod 2, dot v (fun _ => c) = 0) ↔ (∑ k, v k) = 0 := by
  constructor
  · intro H
    have h := H 1
    simpa [dot] using h
  · intro h c
    rw [dot, ← Finset.sum_mul, h, zero_mul]

-- Scope: explicit decomposition of an even vector into pair vectors, fixing `i₀`.
theorem even_eq_sum_pair (i₀ : I) (w : I → ZMod 2) (hw : (∑ k, w k) = 0) :
    w = ∑ i, w i • pair i₀ i := by
  funext k
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul, pair, Pi.add_apply, mul_add,
    Finset.sum_add_distrib]
  rw [← Finset.sum_mul, hw, zero_mul, zero_add]
  simp [e]

-- Scope: every even vector lies in the span of pair vectors (including `I = ∅`).
theorem even_mem_span_pairs (w : I → ZMod 2) (hw : (∑ k, w k) = 0) :
    w ∈ Submodule.span (ZMod 2) (Set.range fun p : I × I => pair p.1 p.2) := by
  rcases isEmpty_or_nonempty I with hI | ⟨⟨i₀⟩⟩
  · have : w = 0 := funext fun i => isEmptyElim i
    rw [this]
    exact Submodule.zero_mem _
  · rw [even_eq_sum_pair i₀ w hw]
    exact Submodule.sum_mem _ (fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i₀, i), rfl⟩))

-- Scope: the pairing B_I × B_I^∨ → F₂ is well defined (constants pair trivially).
theorem dot_well_defined (v w : I → ZMod 2) (c : ZMod 2) (hw : (∑ k, w k) = 0) :
    dot (v + fun _ => c) w = dot v w := by
  simp only [dot, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  rw [← Finset.mul_sum, hw, mul_zero, add_zero]

-- Scope: separation on the B_I side: v pairing trivially with all even w is constant,
-- i.e. zero in F₂^I / ⟨1⟩.
theorem separation_left (v : I → ZMod 2)
    (H : ∀ w : I → ZMod 2, (∑ k, w k) = 0 → dot v w = 0) :
    ∃ c : ZMod 2, v = fun _ => c := by
  obtain ⟨c, hc⟩ := (annihilator_even_eq_const v).1 H
  exact ⟨c, funext hc⟩

-- Scope: separation on the B_I^∨ side: an even w pairing trivially with all v is zero.
theorem separation_right (w : I → ZMod 2) (_hw : (∑ k, w k) = 0)
    (H : ∀ v : I → ZMod 2, dot v w = 0) : w = 0 := by
  funext i
  have h := H (e i)
  rw [e_dot] at h
  exact h

-- Scope: explicit pair witness against any nonconstant function.
theorem pair_witness (v : I → ZMod 2) (hv : ¬ ∃ c : ZMod 2, ∀ i, v i = c) :
    ∃ i j : I, v i ≠ v j ∧ (∑ k, pair i j k) = 0 ∧ dot v (pair i j) = 1 := by
  rcases isEmpty_or_nonempty I with hI | ⟨⟨i₀⟩⟩
  · exact absurd ⟨0, fun i => isEmptyElim i⟩ hv
  · have hex : ∃ i j : I, v i ≠ v j := by
      by_contra hne
      apply hv
      exact ⟨v i₀, fun i => by
        by_contra hi
        exact hne ⟨i, i₀, hi⟩⟩
    obtain ⟨i, j, hij⟩ := hex
    refine ⟨i, j, hij, pair_even i j, ?_⟩
    rw [dot_pair]
    exact zmod2_add_of_ne _ _ hij

end ConicParity

#print axioms ConicParity.annihilator_even_eq_const
#print axioms ConicParity.annihilator_const_eq_even
#print axioms ConicParity.even_eq_sum_pair
#print axioms ConicParity.even_mem_span_pairs
#print axioms ConicParity.dot_well_defined
#print axioms ConicParity.separation_left
#print axioms ConicParity.separation_right
#print axioms ConicParity.pair_witness
