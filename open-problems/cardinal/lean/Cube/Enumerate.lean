import Cube.Normals
import Cube.TableCount
import Mathlib.Data.Fintype.Perm

/-! Relating uniformly chosen subsets of normalized signs to sign tables. -/

namespace Cube

open Finset Submodule
open scoped Classical

noncomputable section

def denseAt {E : Type*} [AddCommGroup E] [Module ℝ E]
    (V : Finset E) (t j : ℕ) : Finset (Finset E) :=
  (dense V t V).filter fun A => A.card = j

namespace Table

variable {R C : Type*} [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C]
  {T : R → Row C}

def column (T : R → Row C) (c : C) (i : R) : ℝ := vector (T i) c

def entries (f : C → R → ℝ) : R → Row C := fun i c => decide (f c i = 1)

omit [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C] in
theorem column_entries {f : C → R → ℝ} (hf : ∀ c, Sign (f c)) :
    column (entries f) = f := by
  funext c i
  rcases hf c i with h | h <;> norm_num [entries, column, vector, h]

omit [Fintype R] [DecidableEq R] [DecidableEq C] in
theorem act_eq (T : R → Row C) (z : C → ℝ) : act T z = ∑ c, z c • column T c := by
  funext i
  simp [act, column, sum_apply, dotProduct]

omit [Fintype R] [DecidableEq R] [DecidableEq C] in
theorem full_of_li (h : LinearIndependent ℝ (column T)) : full T := by
  intro z u he
  rw [act_eq, act_eq] at he
  have hh : ∑ c, (z - u) c • column T c = 0 := by
    simp only [Pi.sub_apply, sub_smul, sum_sub_distrib, he, sub_self]
  exact sub_eq_zero.mp (funext (Fintype.linearIndependent_iff.mp h _ hh))

omit [DecidableEq C] in
theorem full.closure_count {A : Finset (R → ℝ)} (ht : full T)
    (he : (A : Set (R → ℝ)) = Set.range (column T)) (o : R) :
    (closure (normals o) A).card ≤ (candidates T).card := by
  apply card_le_card_of_surjOn (act T)
  intro x hx
  obtain ⟨hx', hs⟩ := mem_closure.mp hx
  rw [he] at hs
  obtain ⟨z, hz⟩ := (mem_span_range_iff_exists_fun ℝ).mp hs
  rw [← act_eq] at hz
  refine ⟨z, ht.mem_candidates.mpr ?_, hz⟩
  intro i
  have hh := (mem_normals.mp hx').1 i
  rw [← hz] at hh
  exact hh

variable {o : R} {L j : ℕ}

abbrev Family (o : R) (L j : ℕ) :=
  denseAt (normals o) (Fintype.card R * L) j

def enumeration (A : Family o L j) : Fin j ≃ A.val :=
  (Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans (mem_filter.mp A.property).2)).symm

def ordered (A : Family o L j) (p : Equiv.Perm (Fin j)) (c : Fin j) : R → ℝ :=
  (enumeration A (p c)).val

theorem ordered_sign (A : Family o L j) (p : Equiv.Perm (Fin j)) (c : Fin j) :
    Sign (ordered A p c) := by
  have hu := (mem_independent.mp (mem_dense.mp (mem_filter.mp A.property).1).1).1
  exact (mem_normals.mp (hu (enumeration A (p c)).property)).1

theorem ordered_range (A : Family o L j) (p : Equiv.Perm (Fin j)) :
    Set.range (ordered A p) = (A.val : Set (R → ℝ)) := by
  ext x
  constructor
  · rintro ⟨c, rfl⟩
    exact (enumeration A (p c)).property
  · intro hx
    obtain ⟨c, hc⟩ := (p.trans (enumeration A)).surjective ⟨x, hx⟩
    exact ⟨c, congrArg Subtype.val hc⟩

theorem ordered_bad (A : Family o L j) (p : Equiv.Perm (Fin j)) :
    entries (ordered A p) ∈ tables R (Fin j) L := by
  have he := column_entries (ordered_sign A p)
  obtain ⟨hai, hat⟩ := mem_dense.mp (mem_filter.mp A.property).1
  have ht : full (entries (ordered A p)) := by
    apply full_of_li
    rw [he]
    exact (mem_independent.mp hai).2.linearIndependent.comp (p.trans (enumeration A))
      (Equiv.injective _)
  have hc := ht.closure_count (A := A.val) (by rw [he, ordered_range]) o
  exact mem_filter.mpr ⟨mem_univ _, ht, hat.trans_le hc⟩

/-- All orderings of distinct normalized sets are distinct sign tables. -/
theorem ordered_count (o : R) (L j : ℕ) :
    (Family o L j).card * j.factorial ≤ (tables R (Fin j) L).card := by
  let f (z : (Family o L j) × Equiv.Perm (Fin j)) : tables R (Fin j) L :=
    ⟨_, ordered_bad z.1 z.2⟩
  have hi : Function.Injective f := by
    rintro ⟨A, p⟩ ⟨B, q⟩ he
    have hu := congrArg (fun T => column T.val) he
    change column (entries (ordered A p)) = column (entries (ordered B q)) at hu
    rw [column_entries (ordered_sign A p), column_entries (ordered_sign B q)] at hu
    have hab : A = B := by
      apply Subtype.ext
      apply coe_inj.mp
      rw [← ordered_range A p, ← ordered_range B q, hu]
    subst B
    have hp : p = q := Equiv.ext fun c =>
      (enumeration A).injective (Subtype.ext (congrFun hu c))
    rw [hp]
  simpa [Fintype.card_perm] using Fintype.card_le_of_injective f hi

end Table
end
end Cube
