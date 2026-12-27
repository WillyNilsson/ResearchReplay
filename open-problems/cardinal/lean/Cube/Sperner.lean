import Cube.Imports
import Mathlib.Combinatorics.SetFamily.LYM
import Mathlib.Data.Nat.Choose.Central

/-! A row estimate for the large-support part of the small-rank bound. -/

namespace Cube.Table

open Finset
open scoped Classical

noncomputable section

abbrev Row (C : Type*) := C → Bool

variable {C : Type*} [Fintype C] [DecidableEq C]

def vector (b : Row C) : C → ℝ := fun i => if b i then 1 else -1

def supp (z : C → ℝ) : Finset C := univ.filter (fun i => z i ≠ 0)

def passes (z : C → ℝ) (b : Row C) : Prop :=
  z ⬝ᵥ vector b = 1 ∨ z ⬝ᵥ vector b = -1

def rows (z : C → ℝ) : Finset (Row C) := univ.filter (passes z)

def positives (J : Finset C) (z : C → ℝ) (b : Row C) : Finset J :=
  univ.filter fun i => 0 < z i.val * vector b i.val

omit [DecidableEq C] in
@[simp] theorem mem_supp {z : C → ℝ} {i : C} : i ∈ supp z ↔ z i ≠ 0 := by
  simp [supp]

@[simp] theorem mem_rows {z : C → ℝ} {b : Row C} : b ∈ rows z ↔ passes z b := by
  simp [rows]

omit [Fintype C] [DecidableEq C] in
@[simp] theorem mem_positive {z : C → ℝ} {b : Row C} {J : Finset C} {i : J} :
    i ∈ positives J z b ↔ 0 < z i.val * vector b i.val := by simp [positives]

/-- Inside a fiber with the other signs and the scalar product fixed,
containment of the positive-coordinate sets implies equality of the rows. -/
theorem row_eq_of_subset {J : Finset C} {z : C → ℝ} (hj : J ⊆ supp z)
    {b c : Row C} (hfix : ∀ i ∉ J, b i = c i)
    (hs : z ⬝ᵥ vector b = z ⬝ᵥ vector c) (hle : positives J z b ⊆ positives J z c) :
    b = c := by
  have he (i : C) (_ : i ∈ univ) : z i * vector b i ≤ z i * vector c i := by
    by_cases hi : i ∈ J
    · have hp : 0 < z i * vector b i → 0 < z i * vector c i := by
        exact fun h => mem_positive.mp (hle ((mem_positive (i := (⟨i, hi⟩ : J))).mpr h))
      cases hb : b i <;> cases hc : c i <;> simp [vector, hb, hc] at hp ⊢ <;> by_contra ht <;> push Not at ht <;> linarith [hp ht]
    · simp [vector, hfix i hi]
  have hall := (sum_eq_sum_iff_of_le he).mp hs
  funext i
  by_cases hi : i ∈ J
  · have hh := mul_left_cancel₀ (mem_supp.mp (hj hi)) (hall i (mem_univ i))
    cases hb : b i <;> cases hc : c i <;> try rfl
    all_goals norm_num [vector, hb, hc] at hh
  · exact hfix i hi

theorem fiber_bound {J : Finset C} {z : C → ℝ} (hj : J ⊆ supp z)
    (y : ℝ) (a : (Jᶜ : Finset C) → Bool) :
    ((univ.filter fun b : Row C => z ⬝ᵥ vector b = y).filter
      fun b => (fun i : (Jᶜ : Finset C) => b i.val) = a).card ≤
      J.card.choose (J.card / 2) := by
  let F := (univ.filter fun b : Row C => z ⬝ᵥ vector b = y).filter
    fun b => (fun i : (Jᶜ : Finset C) => b i.val) = a
  let p := positives J z
  have he (b : Row C) (hb : b ∈ F) (c : Row C) (hc : c ∈ F) (hs : p b ⊆ p c) :
      b = c := by
    obtain ⟨hb', hbf⟩ := mem_filter.mp hb
    obtain ⟨hc', hcf⟩ := mem_filter.mp hc
    exact row_eq_of_subset hj
      (fun i hi => congrFun (hbf.trans hcf.symm) ⟨i, mem_compl.mpr hi⟩)
      ((mem_filter.mp hb').2.trans (mem_filter.mp hc').2.symm) hs
  have hanti : IsAntichain (fun s t : Finset J => s ⊆ t) ↑(F.image p) := by
    intro s hs t ht hn hl
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hs
    obtain ⟨c, hc, rfl⟩ := mem_image.mp ht
    exact hn (congrArg p (he b hb c hc hl))
  have hi : Set.InjOn p (F : Set (Row C)) :=
    fun b hb c hc h => he b hb c hc h.subset
  have h := hanti.sperner
  rw [card_image_of_injOn hi, Fintype.card_coe] at h
  exact h

theorem level_bound {J : Finset C} {z : C → ℝ} (hj : J ⊆ supp z) (y : ℝ) :
    (univ.filter fun b : Row C => z ⬝ᵥ vector b = y).card ≤
      J.card.choose (J.card / 2) * 2 ^ (Fintype.card C - J.card) := by
  let f (b : Row C) := fun i : (Jᶜ : Finset C) => b i.val
  have h := card_le_mul_card_image_of_maps_to
    (s := univ.filter (fun b : Row C => z ⬝ᵥ vector b = y)) (f := f) (t := univ)
    (fun _ _ => mem_univ _) _ (fun a _ => fiber_bound hj y a)
  simpa [card_compl] using h

/-- A two-point Littlewood--Offord estimate. -/
theorem rows_bound {z : C → ℝ} {m : ℕ} (hm : 2*m ≤ (supp z).card) :
    (rows z).card ≤ (2 * m.centralBinom) * 2 ^ (Fintype.card C - 2*m) := by
  obtain ⟨J, hj, hcard⟩ := exists_subset_card_eq hm
  let P (y : ℝ) := univ.filter fun b : Row C => z ⬝ᵥ vector b = y
  have hu : rows z = P 1 ∪ P (-1) := by ext b; simp [P, passes]
  have h (y : ℝ) : (P y).card ≤ m.centralBinom * 2 ^ (Fintype.card C - 2*m) := by
    simpa [P, hcard, Nat.centralBinom_eq_two_mul_choose] using level_bound hj y
  rw [hu, mul_assoc, two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add (h 1) (h (-1)))

end
end Cube.Table
