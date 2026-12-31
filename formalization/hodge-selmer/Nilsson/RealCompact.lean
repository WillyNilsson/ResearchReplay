module

public import Nilsson.RealFinite

/-!
# Compactness for a set of tensor constraints

Each equation is local to finitely many tensors. The sphere condition
for every tensor must occur as an equation, including the case of
radius zero. A second compactness argument patches finite isometries.
-/

@[expose] public section
noncomputable section
namespace Nilsson.Compact

open Finset Set

theorem finite_intersection {Y T : Type*} [TopologicalSpace Y] [CompactSpace Y]
    (p : T → Y → Prop) (closed : ∀ t, IsClosed {y | p t y})
    (finite : ∀ F : Finset T, ∃ y : Y, ∀ t ∈ F, p t y) :
    ∃ y : Y, ∀ t, p t y := by
  obtain ⟨y,_,hy⟩ := isCompact_univ.inter_iInter_nonempty (fun t => {y | p t y}) closed
    (by
      intro F
      obtain ⟨z,hz⟩ := finite F
      exact ⟨z,Set.mem_univ _,Set.mem_iInter₂.mpr hz⟩)
  exact ⟨y,Set.mem_iInter.mp hy⟩

variable {I T : Type*} {X : I → Type*} [∀ i, TopologicalSpace (X i)]

/-- The support and sphere data are independent of any finite solution. -/
structure Constraints (X : I → Type*) [∀ i, TopologicalSpace (X i)] (T : Type*)
    (target : T → ℝ) where
  q : T → (∀ i, X i) → ℝ
  continuous : ∀ t, Continuous (q t)
  supp : T → Finset I
  depends : ∀ t x y, (∀ i ∈ supp t, x i = y i) → q t x = q t y
  sphere : ∀ i, Set (X i)
  compact : ∀ i, IsCompact (sphere i)
  norm : I → T
  detects : ∀ i x, q (norm i) x = target (norm i) ↔ x i ∈ sphere i

namespace Constraints

variable {target : T → ℝ} (C : Constraints X T target)

theorem simultaneous (solve : ∀ F : Finset T, ∃ x, ∀ t ∈ F, C.q t x = target t) :
    ∃ x, ∀ t, C.q t x = target t := by
  classical
  have hn (i : I) : (C.sphere i).Nonempty := by
    obtain ⟨x,hx⟩ := solve {C.norm i}
    exact ⟨x i, (C.detects i x).mp (hx _ (mem_singleton_self _))⟩
  choose z hz using hn
  let Y := ∀ i, C.sphere i
  let _ : ∀ i, CompactSpace (C.sphere i) := fun i => isCompact_iff_compactSpace.mp (C.compact i)
  let forget : Y → ∀ i, X i := fun y i => (y i).val
  have cont : Continuous forget :=
    continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)
  suffices ∃ y : Y, ∀ t, C.q t (forget y) = target t by
    obtain ⟨y,h⟩ := this
    exact ⟨forget y,h⟩
  apply finite_intersection (fun t y => C.q t (forget y) = target t)
    (fun t => isClosed_eq ((C.continuous t).comp cont) continuous_const)
  intro F
  let J := F.biUnion C.supp
  obtain ⟨x,hx⟩ := solve (F ∪ J.image C.norm)
  have hJ (i : I) (hi : i ∈ J) : x i ∈ C.sphere i :=
    (C.detects i x).mp (hx _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi)))
  let y : Y := fun i => if hi : i ∈ J then ⟨x i,hJ i hi⟩ else ⟨z i,hz i⟩
  refine ⟨y,fun t ht => (C.depends t _ x ?_).trans (hx _ (Finset.mem_union_left _ ht))⟩
  intro i hi
  have h : i ∈ J := Finset.mem_biUnion.mpr ⟨t,ht,hi⟩
  simp [forget,y,h]

end Constraints

theorem isometry {L : Type*} {H : L → Type*} [∀ l, TopologicalSpace (H l)]
    [∀ l, CompactSpace (H l)] [∀ i, T2Space (X i)]
    (act : (∀ l, H l) → (∀ i, X i) → ∀ i, X i)
    (x y : ∀ i, X i) (cont : ∀ i, Continuous fun k => act k x i)
    (matchOn : ∀ F : Finset I, ∃ k, ∀ i ∈ F, act k x i = y i) :
    ∃ k, act k x = y := by
  obtain ⟨k,hk⟩ := finite_intersection (fun i k => act k x i = y i)
    (fun i => isClosed_eq (cont i) continuous_const) matchOn
  exact ⟨k,funext hk⟩

end Nilsson.Compact

#print axioms Nilsson.Compact.Constraints.simultaneous
#print axioms Nilsson.Compact.isometry
