import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# CartierIndependence

This file formalizes the "shortest relation" step in the proof of Proposition `onto`
(defect.tex). The forms `dlog g_i` are fixed by the Cartier operator. A shortest relation
among them is normalized at one coefficient. Applying Cartier and subtracting then shows
that all of its coefficients are fixed, that is, they lie in the fixed field (`𝔽_p` there).

Abstract setting:
* `K` is a field and `V` is a `K`-module.
* `σ : K →+* K` is a field endomorphism.
* `C : V →+ V` is additive and `σ`-semilinear, and it fixes every `v i`.
* Every finite relation `∑ c i • v i = 0` whose coefficients are all fixed by `σ` is trivial.

Conclusion: the family `v` is linearly independent over `K`.
-/

namespace CartierIndependence

open Finset

/-- Scope: shortest-relation argument. Suppose `C` is additive and `σ`-semilinear and fixes
each `v i`. Suppose also that every finite relation with `σ`-fixed coefficients is trivial.
Then `v` is `K`-linearly independent. The index type is arbitrary. -/
theorem linearIndependent_of_fixed_relations {K V ι : Type*} [Field K] [AddCommGroup V]
    [Module K V] (v : ι → V) (σ : K →+* K) (C : V →+ V)
    (hC : ∀ (c : K) (x : V), C (c • x) = σ c • C x)
    (hCv : ∀ i, C (v i) = v i)
    (hfix : ∀ (s : Finset ι) (c : ι → K), (∀ i ∈ s, σ (c i) = c i) →
      ∑ i ∈ s, c i • v i = 0 → ∀ i ∈ s, c i = 0) :
    LinearIndependent K v := by
  classical
  rw [linearIndependent_iff']
  have key : ∀ n : ℕ, ∀ s : Finset ι, s.card = n → ∀ g : ι → K,
      ∑ i ∈ s, g i • v i = 0 → ∀ i ∈ s, g i = 0 := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n ih s hs g hg i hi
    by_contra hgi
    -- normalize at the nonzero coefficient `g i`
    obtain ⟨m, hm⟩ : ∃ m : ι → K, ∀ j, m j = (g i)⁻¹ * g j := ⟨_, fun _ => rfl⟩
    have hmrel : ∑ j ∈ s, m j • v j = 0 := by
      have : ∑ j ∈ s, m j • v j = (g i)⁻¹ • ∑ j ∈ s, g j • v j := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl ?_
        intro j _
        rw [hm, mul_smul]
      rw [this, hg, smul_zero]
    -- apply Cartier
    have hCrel : ∑ j ∈ s, σ (m j) • v j = 0 := by
      have h1 := congrArg C hmrel
      rw [map_sum, map_zero] at h1
      rw [← h1]
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [hC, hCv]
    -- subtract
    obtain ⟨d, hd⟩ : ∃ d : ι → K, ∀ j, d j = σ (m j) - m j := ⟨_, fun _ => rfl⟩
    have hdrel : ∑ j ∈ s, d j • v j = 0 := by
      have : ∑ j ∈ s, d j • v j = ∑ j ∈ s, (σ (m j) • v j - m j • v j) := by
        refine Finset.sum_congr rfl ?_
        intro j _
        rw [hd, sub_smul]
      rw [this, Finset.sum_sub_distrib, hCrel, hmrel, sub_zero]
    have hmi : m i = 1 := by rw [hm, inv_mul_cancel₀ hgi]
    have hdi : d i = 0 := by rw [hd, hmi, map_one, sub_self]
    have hdrel' : ∑ j ∈ s.erase i, d j • v j = 0 := by
      rw [Finset.sum_erase (f := fun j => d j • v j) s (by simp [hdi])]
      exact hdrel
    have hlt : (s.erase i).card < n := by
      rw [← hs]
      exact Finset.card_erase_lt_of_mem hi
    have hd0 := ih _ hlt (s.erase i) rfl d hdrel'
    have hfixm : ∀ j ∈ s, σ (m j) = m j := by
      intro j hj
      by_cases hji : j = i
      · rw [hji, hmi, map_one]
      · have := hd0 j (Finset.mem_erase.mpr ⟨hji, hj⟩)
        rw [hd] at this
        exact sub_eq_zero.mp this
    have := hfix s m hfixm hmrel i hi
    rw [hmi] at this
    exact one_ne_zero this
  intro s g hg i hi
  exact key s.card s rfl g hg i hi

end CartierIndependence

#print axioms CartierIndependence.linearIndependent_of_fixed_relations
