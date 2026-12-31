module

public import Nilsson.FourMainPrefix

/-! # Split companion determinants and bounded ordinary determinants -/

@[expose] public section
noncomputable section
namespace Nilsson.FourMain.Column

open Module
open scoped Classical

variable {G K I : Type*} [Group G] [Field K]
  {C : CM G K I} {X Y : Column G K}

theorem Version.det (e : Version C X Y) {g : G} (hg : C.trivial g) :
    LinearEquiv.det (Y.act g) = LinearEquiv.det (X.act g) := by
  have he : Y.act g = (e.e.symm.trans (X.act g)).trans e.e := by
    ext y
    obtain ⟨x,rfl⟩ := e.e.surjective y
    simp [e.action hg]
  rw [he,LinearEquiv.det_conj]

/-- CM companion presented by a spanning list of eigenlines. -/
def Companion (C : CM G K I) (Y : Column G K) : Prop :=
  ∃ (ι : Type) (v : ι → Y.V) (row : ι → Rows I),
    Submodule.span K (Set.range v) = ⊤ ∧
    ∀ g i, Y.act g (v i) = (C.line g (row i) : K) • v i

theorem Companion.fixed (D : Companion C Y) {g : G} (hg : C.trivial g) :
    (Y.act g).toLinearMap = LinearMap.id := by
  obtain ⟨ι,v,r,hv,he⟩ := D
  apply LinearMap.ext_on_range hv
  intro i
  simp [he,(C.trivial_iff _).mp hg]

def block (X Y : Column G K) (g : G) : Module.End K (X.V × Y.V) :=
  (X.act g).toLinearMap.prodMap (Y.act g).toLinearMap

/-- Dual top exterior line on the chosen common embedding block. -/
def SplitTest (X Y : Column G K) : Prop :=
  let e := finBasis K (X.V × Y.V)
  ∀ g v, e.det (block X Y g ∘ v) = e.det v

theorem SplitTest.det (s : SplitTest X Y) (D : Companion C Y) {g : G} (hg : C.trivial g) :
    LinearEquiv.det (X.act g) = 1 := by
  let e := finBasis K (X.V × Y.V)
  have he := s g e
  change e.det (block X Y g ∘ e) = e.det e at he
  rw [e.det_comp,e.det_self,mul_one,block,LinearMap.det_prodMap,D.fixed hg,
    LinearMap.det_id,mul_one] at he
  apply Units.ext
  rw [LinearEquiv.coe_det]
  exact he

universe u

/-- d potentially different versions of the same column, one per
slot. The test only sees balanced tensors after m CM lines. -/
structure Padded (C : CM G K I) (X : Column.{_,_,u} G K) where
  Y : Fin (finrank K X.V) → Column.{_,_,u} G K
  change : ∀ i, Version C X (Y i)
  m : ℕ
  b : I → ℤ
  bound : ∀ i, Allowed m (-b i)
  test : C.Test m b fun g z => ∀ v, (z:K) * (finBasis K X.V).det v =
    (finBasis K X.V).det fun i => (change i).e.symm ((Y i).act g ((change i).e (v i)))

theorem Padded.det (s : Padded C X) {g : G} (hg : C.trivial g) :
    LinearEquiv.det (X.act g) = 1 := by
  let e := finBasis K X.V
  have he : e.det e = e.det ((X.act g).toLinearMap ∘ e) := by
    simpa [e,Version.action _ hg,Function.comp_def] using s.test.compare s.bound hg e
  rw [e.det_comp,e.det_self,mul_one] at he
  apply Units.ext
  rw [LinearEquiv.coe_det]
  exact he.symm

/-- Two allowed sources for the determinant constraint. -/
inductive Volume (C : CM G K I) : Column.{_,_,u} G K → Prop
  | split {X Y : Column.{_,_,u} G K} (D : Companion C Y) (s : SplitTest X Y) : Volume C X
  | padded {X : Column.{_,_,u} G K} (s : Padded C X) : Volume C X
  | version {X Y : Column.{_,_,u} G K} (e : Version C X Y) (s : Volume C X) : Volume C Y

theorem Volume.det (s : Volume C X) {g : G} (hg : C.trivial g) :
    LinearEquiv.det (X.act g) = 1 := by
  induction s with
  | split D h => exact h.det D hg
  | padded h => exact h.det hg
  | version e _ ih => rw [e.det hg,ih]

end Nilsson.FourMain.Column

#print axioms Nilsson.FourMain.Column.SplitTest.det
#print axioms Nilsson.FourMain.Column.Padded.det
#print axioms Nilsson.FourMain.Column.Volume.det
