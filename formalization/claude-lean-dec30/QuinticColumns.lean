import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# QuinticColumns

Integer permutation-sum criterion (Section 5 of the manuscript): for a square
integer matrix `m : I → I → ℤ` over a finite nonempty index type, all
permutation sums `∑ i, m i (σ i)` coincide iff `m i j = r i + c j` for integer
vectors `r`, `c`. The four-entry relation is *derived* here from comparing
permutations differing by a transposition; it is not assumed.
Corollary: if one row is identically zero (a "missing" row), every row is constant.
-/

namespace QuinticColumns

open Finset

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Splitting off two distinct indices from a sum over `univ`. -/
lemma sum_split (f : I → ℤ) {a b : I} (hab : b ≠ a) :
    ∑ x, f x = f a + f b + ∑ x ∈ (univ.erase a).erase b, f x := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ a),
    ← Finset.add_sum_erase _ f (Finset.mem_erase.mpr ⟨hab, Finset.mem_univ b⟩)]
  ring

/-- The four-entry relation, derived from equality of all permutation sums
by comparing two permutations differing by a transposition. -/
lemma four_entry (m : I → I → ℤ)
    (hm : ∀ σ τ : Equiv.Perm I, ∑ x, m x (σ x) = ∑ x, m x (τ x))
    {i i₀ j j₀ : I} (hi : i ≠ i₀) (hj : j ≠ j₀) :
    m i j + m i₀ j₀ = m i j₀ + m i₀ j := by
  obtain ⟨k, hkdef⟩ : ∃ k, Equiv.swap i j i₀ = k := ⟨_, rfl⟩
  have hk : k ≠ j := by
    intro h
    have : i₀ = i := (Equiv.swap i j).injective
      ((hkdef.trans h).trans (Equiv.swap_apply_left i j).symm)
    exact hi this.symm
  let σ : Equiv.Perm I := Equiv.swap k j₀ * Equiv.swap i j
  have hσi : σ i = j := by
    show Equiv.swap k j₀ (Equiv.swap i j i) = j
    rw [Equiv.swap_apply_left]
    exact Equiv.swap_apply_of_ne_of_ne hk.symm hj
  have hσi₀ : σ i₀ = j₀ := by
    show Equiv.swap k j₀ (Equiv.swap i j i₀) = j₀
    rw [hkdef]
    exact Equiv.swap_apply_left k j₀
  let τ : Equiv.Perm I := σ * Equiv.swap i i₀
  have hτi : τ i = j₀ := by
    show σ (Equiv.swap i i₀ i) = j₀
    rw [Equiv.swap_apply_left]
    exact hσi₀
  have hτi₀ : τ i₀ = j := by
    show σ (Equiv.swap i i₀ i₀) = j
    rw [Equiv.swap_apply_right]
    exact hσi
  have h := hm σ τ
  have e1 : ∑ x, m x (σ x) = m i (σ i) + m i₀ (σ i₀)
      + ∑ x ∈ (univ.erase i).erase i₀, m x (σ x) :=
    sum_split (fun x => m x (σ x)) hi.symm
  have e2 : ∑ x, m x (τ x) = m i (τ i) + m i₀ (τ i₀)
      + ∑ x ∈ (univ.erase i).erase i₀, m x (τ x) :=
    sum_split (fun x => m x (τ x)) hi.symm
  have hrest : ∑ x ∈ (univ.erase i).erase i₀, m x (σ x)
      = ∑ x ∈ (univ.erase i).erase i₀, m x (τ x) := by
    apply Finset.sum_congr rfl
    intro x hx
    have h1 : x ≠ i₀ := (Finset.mem_erase.mp hx).1
    have h2 : x ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
    show m x (σ x) = m x (σ (Equiv.swap i i₀ x))
    rw [Equiv.swap_apply_of_ne_of_ne h2 h1]
  rw [hσi, hσi₀] at e1
  rw [hτi, hτi₀] at e2
  linarith

-- Scope: full permutation-sum criterion over an arbitrary finite nonempty
-- index type with decidable equality, integer entries.
theorem perm_sum_const_iff [Nonempty I] (m : I → I → ℤ) :
    (∀ σ τ : Equiv.Perm I, ∑ i, m i (σ i) = ∑ i, m i (τ i)) ↔
      ∃ r c : I → ℤ, ∀ i j, m i j = r i + c j := by
  constructor
  · intro hm
    obtain ⟨i₀⟩ := (inferInstance : Nonempty I)
    refine ⟨fun i => m i i₀ - m i₀ i₀, fun j => m i₀ j, ?_⟩
    intro i j
    show m i j = m i i₀ - m i₀ i₀ + m i₀ j
    by_cases hi : i = i₀
    · rw [hi]; ring
    by_cases hj : j = i₀
    · rw [hj]; ring
    have := four_entry m hm hi hj
    linarith
  · rintro ⟨r, c, h⟩ σ τ
    simp only [h, Finset.sum_add_distrib]
    rw [Equiv.sum_comp σ c, Equiv.sum_comp τ c]

-- Scope: corollary — if all permutation sums agree and one row (inserted for a
-- missing type) is identically zero, then every row is constant.
theorem missing_row_rows_constant (m : I → I → ℤ)
    (hm : ∀ σ τ : Equiv.Perm I, ∑ i, m i (σ i) = ∑ i, m i (τ i))
    (i₀ : I) (h0 : ∀ j, m i₀ j = 0) :
    ∀ i j j', m i j = m i j' := by
  haveI : Nonempty I := ⟨i₀⟩
  obtain ⟨r, c, h⟩ := (perm_sum_const_iff m).mp hm
  intro i j j'
  have a1 := h i j
  have a2 := h i j'
  have a3 := h i₀ j
  have a4 := h i₀ j'
  have b1 := h0 j
  have b2 := h0 j'
  linarith

end QuinticColumns

#print axioms QuinticColumns.perm_sum_const_iff
#print axioms QuinticColumns.missing_row_rows_constant
