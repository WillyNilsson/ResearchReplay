module

public import Nilsson.FourSharpProfile

/-! # Exact individual and restricted-family length formulas -/

@[expose] public section
noncomputable section
namespace Nilsson.FourSharp.Profile

open Finset
open scoped Classical

variable {L T I : Type*} [Group L] [MulAction L T] [Fintype I] (P : Profile L T I)

def tests : Finset ℕ :=
  insert 4 ((univ.filter fun i => ¬ Fixes (P.test i) P.target).image P.cost)

theorem nonempty : P.tests.Nonempty := ⟨4,mem_insert_self _ _⟩

def answer := if Fixes (Set.univ : Set L) P.target then 2 else P.tests.max' P.nonempty

def possible : Set ℕ := {b | 2 ≤ b ∧ Even b ∧ P.enough b}

/-- Corollary individual. We take the least positive even length
bound, appropriate to a family containing a positive-length tensor. -/
theorem individual : IsLeast P.possible P.answer := by
  unfold answer
  split
  next h =>
    exact ⟨⟨le_rfl,⟨1,rfl⟩,P.pairs.mpr h⟩,fun _ hb => hb.1⟩
  next h =>
    have h₄ : 4 ≤ P.tests.max' P.nonempty := le_max' _ _ (mem_insert_self _ _)
    have he : Even (P.tests.max' P.nonempty) := by
      have hh := max'_mem _ P.nonempty
      rcases mem_insert.mp hh with hv|hv
      · rw [hv]
        exact ⟨2,rfl⟩
      obtain ⟨i,_,hi⟩ := mem_image.mp hv
      rw [← hi]
      exact P.even i
    constructor
    · refine ⟨by omega,he,P.sufficient h₄ he ?_⟩
      intro i hi
      apply le_max'
      exact mem_insert_of_mem (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ i,hi⟩))
    rintro b ⟨hb,⟨k,hk⟩,hh⟩
    have hn : b ≠ 2 := by
      rintro rfl
      exact h (P.pairs.mp hh)
    apply max'_le
    intro n hn'
    rcases mem_insert.mp hn' with hv|hv
    · omega
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    exact P.required hh i (mem_filter.mp hi).2

/-- Theorem individual for the full family. The tests on the
given list witness noncontainment in H. -/
theorem all_powers
    (detect : ∀ g : L, (∀ x ∈ P.target, g • x = x) → g ∈ P.H)
    (listed : ∀ i, ∃ g ∈ P.test i, g ∉ P.H) :
    IsLeast P.possible
      (if P.H = ⊤ then 2 else (insert 4 (univ.image P.cost)).max'
        ⟨4,mem_insert_self _ _⟩) := by
  have hh : Fixes (Set.univ : Set L) P.target ↔ P.H = ⊤ := by
    constructor
    · exact fun h => eq_top_iff.mpr (fun g _ => detect g (h g (Set.mem_univ _)))
    intro h g _
    exact P.hodge _ (show g ∈ P.H by rw [h]; trivial)
  have he : P.tests = insert 4 (univ.image P.cost) := by
    have hf : (univ.filter fun i => ¬ Fixes (P.test i) P.target) = univ := by
      apply filter_true_of_mem
      intro i _
      obtain ⟨g,hg,hn⟩ := listed i
      exact fun h => hn (detect g (h _ hg))
    rw [tests,hf]
  have h := P.individual
  unfold answer at h
  simp only [hh] at h
  split
  next hh' => simpa [hh'] using h
  next hh' =>
    rw [ite_eq_right hh'] at h
    have hmax {s t : Finset ℕ} (hs : s.Nonempty) (ht : t.Nonempty) (e : s = t) :
        s.max' hs = t.max' ht := by subst t; rfl
    exact (hmax P.nonempty (show (insert 4 (univ.image P.cost)).Nonempty from
      ⟨4,mem_insert_self _ _⟩) he) ▸ h

end Nilsson.FourSharp.Profile

#print axioms Nilsson.FourSharp.Profile.individual
#print axioms Nilsson.FourSharp.Profile.all_powers
