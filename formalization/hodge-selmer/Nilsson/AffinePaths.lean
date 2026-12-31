module

public import Nilsson.AffineRealVertices

/-!
The integral path group modulo triangles upstairs and the simultaneous
deck action on positions and coefficient vectors. A cone to the origin
gives the upstairs filling explicitly.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Affine.Edge

variable {I L : Type*} [DecidableEq I] [Fintype I] [Fintype L] {s : ℕ}

abbrev Paths (I : Type*) := Chain (Place I × Place I) I

def arc (x y : Place I) := label (I := I) (x,y)

def ends (I : Type*) [DecidableEq I] [Fintype I] : Paths I →ₗ[ℤ] RealChain I :=
  extendLabels fun p => label p.2 - label p.1

def cone (I : Type*) [DecidableEq I] [Fintype I] : RealChain I →ₗ[ℤ] Paths I :=
  extendLabels fun x => arc 0 x

def onPaths (A : AffineMap I s) (τ : Fin s → ℝ) : Paths I →ₗ[ℤ] Paths I :=
  extendLabels fun p => (arc (A.move τ p.1) (A.move τ p.2)).comp A.tangent

theorem ends_arc (x y : Place I) (d : I → ℤ) :
    ends I (arc x y d) = label y d - label x d := by
  rw [ends,arc,extend_label,LinearMap.sub_apply]

theorem cone_label (x : Place I) (d : I → ℤ) :
    cone I (label x d) = arc 0 x d := extend_label _ _ _

theorem onPaths_arc (A : AffineMap I s) (τ : Fin s → ℝ) (x y : Place I) (d : I → ℤ) :
    onPaths A τ (arc x y d) = arc (A.move τ x) (A.move τ y) (A.tangent d) := by
  rw [onPaths,arc,extend_label,LinearMap.comp_apply]

theorem ends_cone (Y : RealChain I) :
    ends I (cone I Y) = Y - label (0 : Place I) (realMass I Y) := by
  induction Y using label_induction with
  | hz => simp
  | ha x y hx hy =>
    simp only [map_add,hx,hy]
    abel
  | hl x d => rw [cone_label,ends_arc,realMass_label]

theorem ends_onPaths (A : AffineMap I s) (τ : Fin s → ℝ) (x : Paths I) :
    ends I (onPaths A τ x) = A.realTransport τ (ends I x) := by
  induction x using label_induction with
  | hz => simp
  | ha x y hx hy => simp only [map_add,hx,hy]
  | hl p d =>
    change ends I (onPaths A τ (arc p.1 p.2 d)) = A.realTransport τ (ends I (arc p.1 p.2 d))
    rw [onPaths_arc,ends_arc,ends_arc,map_sub,realTransport_label,realTransport_label]

def triangle (x y z : Place I) (d : I → ℤ) := arc x y d + arc y z d - arc x z d

theorem ends_triangle (x y z : Place I) (d : I → ℤ) :
    ends I (triangle x y z d) = 0 := by
  simp only [triangle,map_sub,map_add,ends_arc]
  abel

variable (A : L → AffineMap I s) (τ : Fin s → ℝ)

def pathRelations : Submodule ℤ (Paths I) :=
  Submodule.span ℤ {p | (∃ x y z d, p = triangle x y z d) ∨
    (∃ l x y d, p = arc x y d - onPaths (A l) τ (arc x y d))}

omit [Fintype L] in
theorem cone_fill (p : Paths I) :
    p - cone I (ends I p) ∈ pathRelations A τ := by
  induction p using label_induction with
  | hz => simp
  | ha x y hx hy =>
    simp only [map_add,add_sub_add_comm]
    exact Submodule.add_mem _ hx hy
  | hl p d =>
    change arc p.1 p.2 d - cone I (ends I (arc p.1 p.2 d)) ∈ _
    rw [ends_arc,map_sub,cone_label,cone_label]
    apply Submodule.subset_span
    exact Or.inl ⟨0,p.1,p.2,d,by unfold triangle; abel⟩

omit [Fintype L] in
theorem deck_relation (l : L) (p : Paths I) :
    p - onPaths (A l) τ p ∈ pathRelations A τ := by
  induction p using label_induction with
  | hz => simp
  | ha x y hx hy =>
    simp only [map_add,add_sub_add_comm]
    exact Submodule.add_mem _ hx hy
  | hl p d => exact Submodule.subset_span (Or.inr ⟨l,p.1,p.2,d,rfl⟩)

omit [Fintype L] in
theorem closed_upstairs {p : Paths I} (hp : ends I p = 0) : p ∈ pathRelations A τ := by
  simpa only [hp,map_zero,sub_zero] using cone_fill A τ p

end Nilsson.Affine.Edge
