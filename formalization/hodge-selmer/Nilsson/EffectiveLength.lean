module

public import Nilsson.EffectiveCost
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Pi

/-! # Exact character length for prescribed elliptic generators -/

@[expose] public section
noncomputable section
namespace Nilsson.Effective

open Finset
open scoped Classical

variable {I : Type*}

def elliptic (I : Type*) : Set (I → ℤ) :=
  {v | ∃ (i : I) (s : ℤ), (s = 1 ∨ s = -1) ∧ v = Pi.single i s}

variable [Fintype I]

def mass (v : I → ℤ) := ∑ i, (v i).natAbs

theorem mass_add (u v : I → ℤ) : mass (u+v) ≤ mass u + mass v := by
  rw [mass,mass,mass,← sum_add_distrib]
  exact sum_le_sum fun i _ => Int.natAbs_add_le _ _

theorem mass_letter {v : I → ℤ} (h : v ∈ elliptic I) : mass v = 1 := by
  obtain ⟨i,s,hs,rfl⟩ := h
  rcases hs with rfl|rfl <;> simp [mass,Pi.single_apply,apply_ite Int.natAbs]

theorem mass_word (w : List (I → ℤ)) (h : ∀ c ∈ w, c ∈ elliptic I) :
    mass w.sum ≤ w.length := by
  induction w with
  | nil => simp [mass]
  | cons a w ih =>
    rw [List.sum_cons,List.length_cons]
    apply (mass_add _ _).trans
    rw [mass_letter (h _ (List.mem_cons_self ..)),add_comm]
    exact Nat.add_le_add_right (ih (fun c hc => h c (List.mem_cons_of_mem _ hc))) _

omit [Fintype I] in
theorem coordinate (i : I) (a : ℤ) :
    ∃ w, Writes (elliptic I) (Pi.single i a) w ∧ w.length = a.natAbs := by
  let s : ℤ := if 0 ≤ a then 1 else -1
  refine ⟨List.replicate a.natAbs (Pi.single i s),⟨?_,?_⟩,List.length_replicate⟩
  · intro c hc
    exact ⟨i,s,by unfold s; split <;> simp,(List.mem_replicate.mp hc).2⟩
  rw [List.sum_replicate]
  funext j
  rw [Pi.smul_apply, nsmul_eq_mul]
  by_cases h : j = i
  · subst j
    rw [Pi.single_eq_same,Pi.single_eq_same]
    unfold s
    split <;> simp <;> omega
  · rw [Pi.single_eq_of_ne h,Pi.single_eq_of_ne h,mul_zero]

theorem write_mass (v : I → ℤ) : ∃ w, Writes (elliptic I) v w ∧ w.length = mass v := by
  have he (F : Finset I) : ∃ w, Writes (elliptic I) (∑ i ∈ F, Pi.single i (v i)) w ∧
      w.length = ∑ i ∈ F, (v i).natAbs := by
    induction F using Finset.induction_on with
    | empty => exact ⟨[],by simp [Writes]⟩
    | @insert i F hi ih =>
      obtain ⟨u,⟨hu,hs⟩,hl⟩ := ih
      obtain ⟨w,⟨hw,ht⟩,hm⟩ := coordinate i (v i)
      refine ⟨w ++ u,⟨?_,?_⟩,?_⟩
      · intro c hc
        exact (List.mem_append.mp hc).elim (hw c) (hu c)
      · rw [List.sum_append,hs,ht,sum_insert hi]
      · rw [List.length_append,hl,hm,sum_insert hi]
  have hv : ∑ i, Pi.single i (v i) = v := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  simpa only [hv,mass] using he univ

theorem elliptic_length (v : I → ℤ) : length (elliptic I) v = mass v := by
  obtain ⟨w,hw,he⟩ := write_mass v
  obtain ⟨u,⟨hu,hs⟩,hl⟩ := shortest _ ⟨w,hw⟩
  apply le_antisymm ((length_le _ hw).trans he.le)
  rw [← hl,← hs]
  exact mass_word _ hu

end Nilsson.Effective

#print axioms Nilsson.Effective.elliptic_length
