module

public import Nilsson.FourMainCenter

/-!
# From a finite family of simple ideals to the full stabilizer

There are three adjustments in order. Match all specified CM
eigenlines, all adjoint actions, then all scalar actions. Prefix
comparisons give the simultaneous conclusion on the original columns.
-/

@[expose] public section
noncomputable section
namespace Nilsson.FourMain

open Finset
open scoped Classical

universe u

variable {G K I R : Type*} [Group G] [Field K] {T : Column.{_,_,u} G K}

def localLift (C : CM G K I) (N : Subgroup G) (B : R → Set (Column.{_,_,u} G K))
    (i : R) : Set G :=
  {h | h ∈ N ∧ C.trivial h ∧ ∀ j, j ≠ i → ∀ X ∈ B j, X.act h = 1}

/-- N is H for Theorem main. For partial determinant lists N may
also contain the residual tests. The adjoint surjection concerns
only prescribed Lie groups, independently of any element of the
tensor stabilizer. -/
structure Reduction (C : CM G K I) (N : Subgroup G) (A : R → Ideal T)
    (B : R → Set (Column.{_,_,u} G K)) : Prop where
  includeH : C.H ≤ N
  lift : ∃ Inn : ∀ i, Set ((A i).J ≃ₗ[K] (A i).J),
    (∀ i, Ideal.Diagram C (A i) (Inn i)) ∧
    ∀ a : ∀ i, (A i).J ≃ₗ[K] (A i).J, (∀ i, a i ∈ Inn i) →
      ∃ h ∈ N, C.trivial h ∧ ∀ i, (A i).adjoint h = a i
  center : ∀ i, Ideal.Center C (A i) (localLift C N B i) (B i)

namespace Reduction
variable {C : CM G K I} {N : Subgroup G} {A : R → Ideal T}
  {B : R → Set (Column.{_,_,u} G K)} (D : Reduction C N A B)

include D
variable [IsAlgClosed K]

theorem adjoint {g : G} (hg : C.trivial g) :
    ∃ h ∈ N, C.trivial (h⁻¹ * g) ∧ ∀ i, (A i).adjoint (h⁻¹ * g) = 1 := by
  obtain ⟨Inn,diagrams,lift⟩ := D.lift
  obtain ⟨h,hh,ht,he⟩ :=
    lift (fun i => (A i).adjoint g) (fun i => (diagrams i).inner hg)
  refine ⟨h,hh,C.correct hg ht,fun i => ?_⟩
  rw [map_mul,map_inv,he,inv_mul_cancel]

theorem centers {g : G} (hg : C.trivial g) (ha : ∀ i, (A i).adjoint g = 1)
    (s : Finset R) :
    ∃ h ∈ N, C.trivial h ∧
      (∀ i ∈ s, ∀ X ∈ B i, X.act g = X.act h) ∧
      (∀ i ∉ s, ∀ X ∈ B i, X.act h = 1) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,N.one_mem,map_one C.line,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨a,ha',ht,he,hf⟩ := ih
    obtain ⟨b,⟨hb,hb',hs⟩,hb''⟩ := (D.center i).matching hg (ha i)
    refine ⟨a*b,N.mul_mem ha' hb,?_,?_,?_⟩
    · unfold CM.trivial at *
      rw [map_mul,ht,hb',one_mul]
    · intro j hj X hx
      rw [map_mul]
      rcases mem_insert.mp hj with rfl|h
      · rw [hf _ hi _ hx,one_mul,hb'' _ hx]
      have hji : j ≠ i := by rintro rfl; contradiction
      rw [hs _ hji _ hx,mul_one,he _ h _ hx]
    · intro j hj X hx
      simp only [mem_insert,not_or] at hj
      rw [map_mul,hf j hj.2 _ hx,hs j hj.1 _ hx,one_mul]

variable [Fintype R] [Fintype I] [Nonempty I]

/-- The matching element is uniform on every original summand,
and hence on all powers simultaneously. -/
theorem stabilize (g : G) :
    ∃ h ∈ N, ∀ X, Column.Build C (⋃ i, B i) X → X.act g = X.act h := by
  obtain ⟨a,ha,ht⟩ := C.normalize g
  obtain ⟨b,hb,hb',he⟩ := D.adjoint ht
  obtain ⟨c,hc,hc',hf,_⟩ := D.centers hb' he univ
  refine ⟨a*(b*c),N.mul_mem (D.includeH ha) (N.mul_mem hb hc),?_⟩
  intro X hx
  have hh := hx.agree hb' hc' (by
    intro Y hy
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hy
    exact hf _ (mem_univ i) _ hi)
  rw [map_mul,map_mul,map_inv,map_inv,inv_mul_eq_iff_eq_mul,
    inv_mul_eq_iff_eq_mul] at hh
  rwa [map_mul,map_mul]

/-- The restriction to the original product lies in the prescribed
subgroup L₀, given detection by its irreducible columns. -/
theorem restrict {L : Type*} [Group L] (q : G →* L) (L₀ : Subgroup L)
    (hq : ∀ h ∈ N, q h ∈ L₀)
    (original : Set (Column.{_,_,u} G K))
    (built : ∀ X ∈ original, Column.Build C (⋃ i, B i) X)
    (detect : ∀ g, (∀ X ∈ original, X.Fix g) → q g = 1) (g : G) : q g ∈ L₀ := by
  obtain ⟨h,hh,he⟩ := D.stabilize g
  have hk : q (h⁻¹ * g) = 1 := by
    apply detect
    intro X hx x
    rw [map_mul,map_inv,he _ (built X hx),inv_mul_cancel]
    rfl
  rw [map_mul,map_inv,inv_mul_eq_one] at hk
  rw [← hk]
  exact hq h hh

end Reduction
end Nilsson.FourMain

#print axioms Nilsson.FourMain.Reduction.adjoint
#print axioms Nilsson.FourMain.Reduction.centers
#print axioms Nilsson.FourMain.Reduction.stabilize
#print axioms Nilsson.FourMain.Reduction.restrict
