module

public import Nilsson.WaveLaplace
import Mathlib.LinearAlgebra.Finsupp.Span

/-! Gluing positive definite forms across pairwise orthogonal subspaces.
No independence hypothesis is needed, even for an infinite index set. -/
@[expose] public section
noncomputable section
namespace Nilsson.Wave
open Module LinearMap
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

structure Positive (q : Pairing V) (U : Submodule ℝ V) : Prop where
  sym : ∀ x ∈ U, ∀ y ∈ U, q x y = q y x
  pos : ∀ x ∈ U, x ≠ 0 → 0 < q x x

namespace Positive
variable {q : Pairing V} {U W : Submodule ℝ V}

lemma nonneg (h : Positive q U) (x : V) (hx : x ∈ U) : 0 ≤ q x x := by
  by_cases e : x = 0
  · simp [e]
  exact (h.pos x hx e).le

theorem sup (hu : Positive q U) (hw : Positive q W)
    (ho : ∀ x ∈ U, ∀ y ∈ W, q x y = 0 ∧ q y x = 0) : Positive q (U ⊔ W) := by
  constructor
  · intro x hx y hy
    obtain ⟨u,hu',v,hv,rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hy
    simp only [map_add,LinearMap.add_apply,(ho _ hu' _ hb).1,(ho _ hu' _ hb).2,
      (ho _ ha _ hv).1,(ho _ ha _ hv).2,hu.sym _ hu' _ ha,hw.sym _ hv _ hb]
  intro x hx ne
  obtain ⟨u,hu',v,hv,rfl⟩ := Submodule.mem_sup.mp hx
  simp only [map_add,LinearMap.add_apply,(ho _ hu' _ hv).1,(ho _ hu' _ hv).2,add_zero,zero_add]
  by_cases e : u = 0
  · exact add_pos_of_nonneg_of_pos (hu.nonneg _ hu')
      (hw.pos _ hv (fun f => ne (by simp [e,f])))
  exact add_pos_of_pos_of_nonneg (hu.pos _ hu' e) (hw.nonneg _ hv)

theorem span {I : Type*} (P : I → Submodule ℝ V) (hp : ∀ i, Positive q (P i))
    (ho : ∀ i j, i ≠ j → ∀ x ∈ P i, ∀ y ∈ P j, q x y = 0) :
    Positive q (⨆ i, P i) := by
  classical
  have fin : ∀ s : Finset I, Positive q (⨆ i ∈ s, P i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => constructor <;> simp
    | @insert i s hi ih =>
      rw [Finset.iSup_insert]
      apply (hp i).sup ih
      intro x hx y hy
      have zero : q x 0 = 0 ∧ q 0 x = 0 := by simp
      have add : ∀ u v, (q x u = 0 ∧ q u x = 0) → (q x v = 0 ∧ q v x = 0) →
          q x (u+v) = 0 ∧ q (u+v) x = 0 := by
        rintro u v ⟨a,b⟩ ⟨c,d⟩
        simp [a,b,c,d]
      refine Submodule.iSup_induction (motive := fun v => q x v = 0 ∧ q v x = 0) _ hy ?_ zero add
      intro j z hz
      refine Submodule.iSup_induction (motive := fun v => q x v = 0 ∧ q v x = 0) _ hz ?_ zero add
      intro hj w hw
      have ne : i ≠ j := by rintro rfl; contradiction
      exact ⟨ho _ _ ne _ hx _ hw, ho _ _ ne.symm _ hw _ hx⟩
  constructor
  · intro x hx y hy
    obtain ⟨s,hs⟩ := Submodule.mem_iSup_iff_exists_finset.mp hx
    obtain ⟨t,ht⟩ := Submodule.mem_iSup_iff_exists_finset.mp hy
    have inc (a b : Finset I) (h : a ⊆ b) :
        (⨆ i ∈ a, P i) ≤ ⨆ i ∈ b, P i :=
      iSup_mono fun _ => iSup_le fun hi => le_iSup_of_le (h hi) le_rfl
    exact (fin (s ∪ t)).sym x (inc _ _ Finset.subset_union_left hs)
      y (inc _ _ Finset.subset_union_right ht)
  intro x hx
  obtain ⟨s,hs⟩ := Submodule.mem_iSup_iff_exists_finset.mp hx
  exact (fin s).pos _ hs

end Positive
end Nilsson.Wave
