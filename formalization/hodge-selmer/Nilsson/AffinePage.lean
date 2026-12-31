module

public import Nilsson.AffineRelations
import Mathlib.Tactic.Abel

/-!
The obstruction criterion on every page, for an arbitrary rational
cubical chain with coefficients in the full exterior power.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Affine
open Module exteriorPower Letter

variable {m r : ℕ}

def entries (H : Fin m → Fin m → ℚ) : Chain m :=
  ∑ j, ∑ k, H j k • single j k

theorem boundary_sum {ι : Type*} (s : Finset ι) (A : ι → Chain m) :
    boundary (∑ i ∈ s, A i) = ∑ i ∈ s, boundary (A i) :=
  map_sum (boundaryMap m) A s

theorem boundary_entries (A : Chain m) :
    boundary (entries (J A)) = ∑ j, dg j (horizontalPart (A.1 j)) := by
  simp only [entries,boundary_sum,boundary_smul,single,boundary_G,J,
    horizontalPart,map_sum,map_smul]
  rfl

theorem decomposition (A : Chain m)
    (hmix : ∀ j i, i.val = 0 ∨ i.val = j.val + 1 → d A j i = b A i j) :
    boundary A - boundary (entries (J A)) ∈ nulls m := by
  have hg := (nulls m).sum_mem (t := Finset.univ) fun j _ => null_G j (reconstruct (A.1 j))
  have hk := (nulls m).sum_mem (t := Finset.univ) fun i _ => null_K i (reconstruct (A.2 i))
  have hv : ∑ i, dk i (verticalPart (A.2 i)) ∈ nulls m := by
    simp only [verticalPart,map_sum,map_smul]
    apply (nulls _).sum_mem
    intro i _
    apply (nulls _).sum_mem
    intro l _
    apply (nulls _).smul_mem
    simpa only [vertical,boundary_K] using vertical_null i l
  have hpair (j i : Fin m) : d A j i • dg j (term (full o (h i))) +
      b A i j • dk i (term (full o (f j))) ∈ nulls m := by
    by_cases hi : i.val = 0 ∨ i.val = j.val + 1
    · rw [hmix _ _ hi,← smul_add,add_comm]
      apply (nulls _).smul_mem
      simpa only [mixed,ite_eq_left hi,horizontal,vertical,boundary_add,boundary_G,boundary_K]
        using mixed_null i j
    apply (nulls _).add_mem ((nulls _).smul_mem _ (unused _ _ hi))
    apply (nulls _).smul_mem
    simpa only [mixed,ite_eq_right hi,add_zero,vertical,boundary_K] using mixed_null i j
  have hp : (∑ j, dg j (verticalPart (A.1 j))) + (∑ i, dk i (horizontalPart (A.2 i))) ∈
      nulls m := by
    simp only [verticalPart,horizontalPart,map_sum,map_smul]
    nth_rw 2 [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    apply (nulls _).sum_mem
    intro j _
    rw [← Finset.sum_add_distrib]
    exact (nulls _).sum_mem fun i _ => hpair j i
  have hh := (nulls _).add_mem ((nulls _).add_mem hg hk) ((nulls _).add_mem hv hp)
  rw [boundary_entries]
  convert hh using 1
  simp only [boundary,leadingPart,map_sub,map_add,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  abel

theorem Survives.of_null {A B : Chain m}
    (h : boundary A - boundary B ∈ nulls m) (hs : Survives r B) : Survives r A := by
  obtain ⟨X,hX,eX⟩ := hs
  obtain ⟨Y,hY,eY⟩ := h
  change boundary Y = _ at eY
  refine ⟨X - Y, (higher _).sub_mem hX hY, ?_⟩
  rw [show boundary (A + (X - Y)) = boundary (B+X) by
        rw [boundary_add,boundary_add,boundary_sub,eY]; abel]
  exact eX

def survivors (m r : ℕ) : Submodule ℚ (Chain m) where
  carrier := {A | Survives r A}
  add_mem' := Survives.add
  zero_mem' := Survives.zero
  smul_mem' := fun c _ ha => Survives.smul ha c

theorem Survives.sum {ι : Type*} [Fintype ι] (A : ι → Chain m)
    (hA : ∀ i, Survives r (A i)) : Survives r (∑ i, A i) :=
  (survivors m r).sum_mem fun i _ => hA i

theorem Tests.rows {A : Chain m} (t : Tests r A) : Survives r (entries (J A)) := by
  have he : entries (J A) =
      ∑ j, ∑ k, ((if j ≤ k then J A j k • single j k else 0) +
        (if j < k then J A j k • single k j else 0)) := by
    simp only [Finset.sum_add_distrib]
    conv_rhs => rhs; rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [t.symmetric k j]
    split_ifs <;> first | omega | simp
  rw [he]
  apply Survives.sum
  intro j
  apply Survives.sum
  intro k
  by_cases hz : J A j k = 0
  · simpa [hz] using (Survives.zero : Survives r (0 : Chain m))
  rcases lt_trichotomy j k with hjk|rfl|hkj
  · rw [ite_eq_left hjk.le,ite_eq_left hjk,← smul_add]
    apply (pair_survival _ _ hjk _ _ hz).mpr
    have e : r ≤ depth j k := le_of_not_gt fun h => hz (t.support _ _ h)
    have f : r ≤ depth k j := le_of_not_gt fun h => hz ((t.symmetric _ _).trans (t.support _ _ h))
    simp only [depth,bottom,ite_eq_right hjk.not_gt,ite_eq_left hjk] at e f
    omega
  · rw [ite_eq_left le_rfl,ite_eq_right (lt_irrefl _),add_zero]
    have hj : j.val+1 = m := by
      have hh := mt (t.diagonal j) hz
      omega
    apply (arbitrary_late _ hj _ _ hz).mpr
    have e : r ≤ depth j j := le_of_not_gt fun h => hz (t.support _ _ h)
    simpa [depth,bottom,hj] using e
  · rw [ite_eq_right hkj.not_ge,ite_eq_right hkj.not_gt,add_zero]
    exact Survives.zero

/-- All four tests together are sufficient. This includes arbitrary
higher-order terms on every generator, with no specified normal form. -/
theorem page_iff (hr : 2 ≤ r) (A : Chain m) : Survives r A ↔ Tests r A :=
  ⟨Survives.tests hr, fun t => Survives.of_null (decomposition A t.mixed) t.rows⟩

/-- Exactly the mixed compatibility equations remain for a full lift
once the horizontal matrix is zero. -/
theorem full_iff (A : Chain m) : Lifts A ↔
    (∀ j k, J A j k = 0) ∧ (∀ j i, i.val = 0 ∨ i.val = j.val+1 → d A j i = b A i j) := by
  refine ⟨fun h => ⟨h.no_horizontal,(Survives.tests le_rfl (h.survives 2)).mixed⟩, ?_⟩
  rintro ⟨hJ,hM⟩
  rw [lifts_iff]
  simpa [entries,hJ] using decomposition A hM

theorem stable (hr : 2 ≤ r) (hm : m < r) (A : Chain m) : Survives r A ↔ Lifts A := by
  refine ⟨fun h => (full_iff _).mpr ⟨?_,(h.tests hr).mixed⟩,fun h => h.survives r⟩
  intro j k
  apply h.horizontal
  unfold depth
  omega

end Nilsson.Affine
