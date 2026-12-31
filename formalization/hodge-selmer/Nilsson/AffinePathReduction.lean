module

public import Nilsson.AffinePaths

/-!
Equivalence of paths modulo deck relations and triangles is detected
exactly by a sum of deck differences on vertices of total coefficient
zero for each generator.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Affine.Edge

variable {I L : Type*} [DecidableEq I] [Fintype I] [Fintype L] {s : ℕ}

variable (A : L → AffineMap I s) (τ : Fin s → ℝ)

theorem realDemand_single [DecidableEq L] (l : L) (y : RealChain I) :
    realDemand A τ (Pi.single l y) = y - (A l).realTransport τ y := by
  rw [realDemand_apply,Finset.sum_eq_single l]
  · simp
  · intro l' _ hne
    simp [Pi.single_eq_of_ne hne]
  · simp

theorem relations_boundary {p : Paths I} (hp : p ∈ pathRelations A τ) :
    ∃ Y : L → RealChain I, (∀ l, realMass I (Y l) = 0) ∧ ends I p = realDemand A τ Y := by
  classical
  unfold pathRelations at hp
  induction hp using Submodule.span_induction with
  | mem p hp =>
    rcases hp with ⟨x,y,z,d,rfl⟩|⟨l,x,y,d,rfl⟩
    · exact ⟨0,by simp,by rw [ends_triangle,map_zero]⟩
    refine ⟨Pi.single l (ends I (arc x y d)),?_,?_⟩
    · intro k
      by_cases e : k = l
      · subst k
        simp only [Pi.single_eq_same,ends_arc,map_sub,realMass_label,sub_self]
      simp [Pi.single_eq_of_ne e]
    rw [realDemand_single,map_sub,ends_onPaths]
  | zero => exact ⟨0,by simp,by simp⟩
  | add p q _ _ hp hq =>
    obtain ⟨Y,hy,hp⟩ := hp
    obtain ⟨Z,hz,hq⟩ := hq
    exact ⟨Y+Z,by simp [hy,hz],by rw [map_add,map_add,hp,hq]⟩
  | smul a p _ hp =>
    obtain ⟨Y,hy,hp⟩ := hp
    exact ⟨a • Y,by simp [hy],by rw [map_zsmul,map_zsmul,hp]⟩

theorem of_relations_boundary {p : Paths I} (Y : L → RealChain I)
    (hy : ∀ l, realMass I (Y l) = 0) (hp : ends I p = realDemand A τ Y) :
    p ∈ pathRelations A τ := by
  let q := ∑ l, (cone I (Y l) - onPaths (A l) τ (cone I (Y l)))
  have hq : q ∈ pathRelations A τ :=
    Submodule.sum_mem _ (fun l _ => deck_relation A τ l _)
  have he : ends I q = ends I p := by
    simp only [q,hp,realDemand_apply,map_sum,map_sub,ends_onPaths,ends_cone,hy,map_zero,sub_zero]
  have hz : p-q ∈ pathRelations A τ := closed_upstairs A τ (by rw [map_sub,he,sub_self])
  simpa only [sub_add_cancel] using Submodule.add_mem _ hz hq

theorem relations_iff (p : Paths I) :
    p ∈ pathRelations A τ ↔
      ∃ Y : L → RealChain I, (∀ l, realMass I (Y l) = 0) ∧ ends I p = realDemand A τ Y :=
  ⟨relations_boundary _ _, fun ⟨Y,hy,hp⟩ => of_relations_boundary _ _ Y hy hp⟩

def cycleCondition (d : L → I → ℤ) := (∑ l, ((A l).tangent (d l) - d l)) = 0

theorem cycle_of_balanced {d : L → I → ℤ} (h : Balanced A d) : cycleCondition A d := by
  funext i
  simp only [Finset.sum_apply,Pi.sub_apply,AffineMap.tangent_apply,h.cycle,Pi.zero_apply]

/-- A based loop is lifted from the image of the origin back to the
origin, carrying the transported coefficient. -/
def based (d : L → I → ℤ) :=
  ∑ l, arc ((A l).move τ 0) 0 ((A l).tangent (d l))

theorem ends_based {d : L → I → ℤ} (h : cycleCondition A d) :
    ends I (based A τ d) = realDemand A τ (fun l => label (0 : Place I) (d l)) := by
  have he : (∑ l, (A l).tangent (d l)) = ∑ l, d l :=
    sub_eq_zero.mp (by rw [← Finset.sum_sub_distrib]; exact h)
  simp only [based,map_sum,ends_arc,realDemand_apply,realTransport_label,Finset.sum_sub_distrib]
  rw [← map_sum,he,map_sum]

def Represents (d : L → I → ℤ) (p : Paths I) : Prop :=
  ∃ Y : L → RealChain I, (∀ l, realMass I (Y l) = d l) ∧ ends I p = realDemand A τ Y

theorem represents_iff {d : L → I → ℤ} (h : cycleCondition A d) (p : Paths I) :
    Represents A τ d p ↔ p - based A τ d ∈ pathRelations A τ := by
  let Z := fun l => label (0 : Place I) (d l)
  have hz : ∀ l, realMass I (Z l) = d l := fun l => realMass_label _ _
  rw [relations_iff,map_sub,ends_based A τ h]
  constructor
  · rintro ⟨Y,hy,hp⟩
    refine ⟨Y-Z,by simp [hy,hz],?_⟩
    rw [map_sub,hp]
  rintro ⟨Y,hy,hp⟩
  refine ⟨Y+Z,by simp [hy,hz],?_⟩
  rw [map_add]
  exact sub_eq_iff_eq_add.mp hp

end Nilsson.Affine.Edge
