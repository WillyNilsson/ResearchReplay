module

public import Nilsson.FourMainDiagram
public import Nilsson.FourMainWedge

/-!
# The scalar remaining on the single-factor columns

The external lift data here describe only the usual characters
of a simply connected center. The determinant-free linear alternative
allows an already available torus.
-/

@[expose] public section
noncomputable section
namespace Nilsson.FourMain

open Module
universe u

variable {G K I : Type*} [Group G] [Field K] {T : Column.{_,_,u} G K}
  {C : CM G K I} {X Y : Column.{_,_,u} G K}

namespace Column

theorem Wedge.built {B : Set (Column.{_,_,u} G K)} (p : Wedge C X) (h : X ∈ B)
    (j : ℕ) (hj : 1 ≤ j) (hd : j ≤ finrank K X.V) : Build C B (p.R j) := by
  induction j, hj using Nat.le_induction with
  | base => exact .version p.first (.leaf _ h)
  | succ j hj ih =>
    exact .product (p.mul j hj hd) (ih (Nat.le_of_succ_le hd)) (.leaf _ h)

theorem scalar_agree {g h : G} {z : Kˣ} (hg : X.Scalar g z) (hh : X.Scalar h z) :
    X.act g = X.act h := LinearEquiv.ext fun v => (hg v).trans (hh v).symm

end Column

namespace Ideal

/-- S consists of permitted elements acting trivially on CM and the
other simple factors. No condition on the action outside the indicated
columns is needed in the center character formulas. -/
inductive Center (C : CM G K I) (A : Ideal T) (S : Set G) :
    Set (Column.{_,_,u} G K) → Prop
  | wedge {X : Column.{_,_,u} G K} (e : A.Occurs X) (p : Column.Wedge C X)
      (lift : ∀ z : Kˣ, z ^ finrank K X.V = 1 → ∃ h ∈ S, X.Scalar h z) :
      Center C A S {X}
  | linear {X Y : Column.{_,_,u} G K} (e : A.Occurs X) (f : A.Occurs Y)
      (p : Column.Pair C X Y) (s : Column.Volume C X)
      (lift : ∀ z : Kˣ, z ^ finrank K X.V = 1 → ∃ h ∈ S, X.Scalar h z ∧ Y.Scalar h z⁻¹) :
      Center C A S {X,Y}
  | torus {X Y : Column.{_,_,u} G K} (e : A.Occurs X) (f : A.Occurs Y)
      (p : Column.Pair C X Y)
      (lift : ∀ z : Kˣ, ∃ h ∈ S, X.Scalar h z ∧ Y.Scalar h z⁻¹) :
      Center C A S {X,Y}
  | self {X : Column.{_,_,u} G K} (e : A.Occurs X) (p : Column.Pair C X X)
      (lift : ∀ z : Kˣ, z^2 = 1 → ∃ h ∈ S, X.Scalar h z) :
      Center C A S {X}
  | even {X Y : Column.{_,_,u} G K} (e : A.Occurs X) (f : A.Occurs Y)
      (p : Column.Pair C X X) (q : Column.Pair C Y Y)
      (lift : ∀ z w : Kˣ, z^2 = 1 → w^2 = 1 → ∃ h ∈ S, X.Scalar h z ∧ Y.Scalar h w) :
      Center C A S {X,Y}
  | odd {X Y : Column.{_,_,u} G K} (e : A.Occurs X) (f : A.Occurs Y)
      (p : Column.Pair C X Y) (s : Column.Spin C X)
      (lift : ∀ z : Kˣ, z^4 = 1 → ∃ h ∈ S, X.Scalar h z ∧ Y.Scalar h z⁻¹) :
      Center C A S {X,Y}

variable [IsAlgClosed K] {A : Ideal T} {S : Set G}

private theorem dual_match {g : G} (hg : C.trivial g) (ha : A.adjoint g = 1)
    (e : A.Occurs X) (f : A.Occurs Y) (p : Column.Pair C X Y)
    (lift : ∀ z : Kˣ, X.Scalar g z → ∃ h ∈ S, X.Scalar h z ∧ Y.Scalar h z⁻¹) :
    ∃ h ∈ S, ∀ R ∈ ({X,Y} : Set _), R.act g = R.act h := by
  obtain ⟨z,hz⟩ := e.scalar ha
  obtain ⟨w,hw⟩ := f.scalar ha
  obtain ⟨h,hh,hx,hy⟩ := lift z hz
  have he : z⁻¹ = w := inv_eq_of_mul_eq_one_right (p.dual hg hz hw)
  rw [he] at hy
  exact ⟨h,hh,by simp [Column.scalar_agree hz hx,Column.scalar_agree hw hy]⟩

/-- Simultaneous match on all generating nodes of a single ideal.
The correction is a single group element from the allowed lifts. -/
theorem Center.matching {B : Set (Column.{_,_,u} G K)} (p : Center C A S B)
    {g : G} (hg : C.trivial g) (ha : A.adjoint g = 1) :
    ∃ h ∈ S, ∀ R ∈ B, R.act g = R.act h := by
  cases p with
  | wedge e p lift =>
    obtain ⟨z,hz⟩ := e.scalar ha
    obtain ⟨h,hh,hx⟩ := lift z (p.root hg hz)
    exact ⟨h,hh,by simp [Column.scalar_agree hz hx]⟩
  | linear e f p s lift =>
    refine dual_match hg ha e f p (fun z hz => lift z ?_)
    rw [← Column.scalar_det hz,s.det hg]
  | torus e f p lift => exact dual_match hg ha e f p (fun z _ => lift z)
  | self e p lift =>
    obtain ⟨z,hz⟩ := e.scalar ha
    obtain ⟨h,hh,hx⟩ := lift z (p.square hg hz)
    exact ⟨h,hh,by simp [Column.scalar_agree hz hx]⟩
  | even e f p q lift =>
    obtain ⟨z,hz⟩ := e.scalar ha
    obtain ⟨w,hw⟩ := f.scalar ha
    obtain ⟨h,hh,hx,hy⟩ := lift z w (p.square hg hz) (q.square hg hw)
    exact ⟨h,hh,by simp [Column.scalar_agree hz hx,Column.scalar_agree hw hy]⟩
  | odd e f p s lift =>
    exact dual_match hg ha e f p (fun z hz => lift z (s.fourth hg hz))

end Ideal
end Nilsson.FourMain

#print axioms Nilsson.FourMain.Column.Wedge.built
#print axioms Nilsson.FourMain.Ideal.Center.matching
