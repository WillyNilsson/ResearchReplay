module

public import Nilsson.MotiveLift

/-! The two ideals from mixed.tex in a preadditive category. H is the
realization functor, Q retains the specified Hodge rows, and U describes
the motives through which the Lefschetz ideal factors. -/
@[expose] public section
noncomputable section
namespace Nilsson.Motive
open CategoryTheory

variable {C D R : Type*} [Category C] [Category D] [Category R]
    [Preadditive C] [Preadditive D] [Preadditive R]
    {M N P : C} {X Y : D}

/-- Split image, the only semisimplicity used in the ideal equality. -/
structure Image (f : X ⟶ Y) where
  obj : D
  project : X ⟶ obj
  sectionMap : obj ⟶ X
  embed : obj ⟶ Y
  retract : Y ⟶ obj
  left : sectionMap ≫ project = 𝟙 _
  right : embed ≫ retract = 𝟙 _
  factor : project ≫ embed = f

omit [Preadditive D] in
theorem Image.cut {f : X ⟶ Y} (I : Image f) :
    I.sectionMap ≫ f ≫ I.retract = 𝟙 _ := by
  calc
    _ = I.sectionMap ≫ (I.project ≫ I.embed) ≫ I.retract :=
      congrArg (fun g : X ⟶ Y => I.sectionMap ≫ g ≫ I.retract) I.factor.symm
    _ = _ := by rw [Category.assoc I.project,I.right,Category.comp_id,I.left]

def Through (U : C → Prop) (f : M ⟶ N) : Prop :=
  ∃ P, U P ∧ ∃ (a : M ⟶ P) (b : P ⟶ N), a ≫ b = f

omit [Preadditive C] in
theorem Through.pre {U : C → Prop} {f : M ⟶ N} (h : Through U f) (g : P ⟶ M) :
    Through U (g ≫ f) := by
  obtain ⟨B,hB,a,b,rfl⟩ := h
  exact ⟨B,hB,g ≫ a,b,Category.assoc _ _ _⟩

omit [Preadditive C] in
theorem Through.post {U : C → Prop} {f : M ⟶ N} (h : Through U f) (g : N ⟶ P) :
    Through U (f ≫ g) := by
  obtain ⟨B,hB,a,b,rfl⟩ := h
  exact ⟨B,hB,a,b ≫ g,(Category.assoc _ _ _).symm⟩

variable (H : C ⥤ D) [H.Additive] (Q : D ⥤ R) (U : C → Prop)

/-- Hodge structures killed by Q occur as summands of realizations of
objects in U. This is the effective realization input with the twist. -/
def Realizes : Prop :=
  ∀ X, 𝟙 (Q.obj X) = 0 → ∃ P, U P ∧
    ∃ (a : X ⟶ H.obj P) (b : H.obj P ⟶ X), a ≫ b = 𝟙 _

def Kills : Prop := ∀ P, U P → 𝟙 (Q.obj (H.obj P)) = 0

def RowsZero (f : M ⟶ N) : Prop := Q.map (H.map f) = 0

omit [Preadditive C] [Preadditive D] [H.Additive] in
theorem kills (h : Kills H Q U) {f : M ⟶ N} (hf : Through U f) : RowsZero H Q f := by
  obtain ⟨P,hP,a,b,rfl⟩ := hf
  rw [RowsZero,H.map_comp,Q.map_comp,← Category.id_comp (Q.map (H.map b)),h P hP]
  simp

omit [Preadditive D] in
theorem image_zero {f : X ⟶ Y} (I : Image f) (h : Q.map f = 0) :
    𝟙 (Q.obj I.obj) = 0 := by
  rw [← Q.map_id,← I.cut,Q.map_comp,Q.map_comp,h]
  simp

/-- Lemma ideals, in both directions. -/
theorem ideals [H.Full] (realize : Realizes H Q U) (kill : Kills H Q U)
    (f : M ⟶ N) (I : Image (H.map f)) :
    RowsZero H Q f ↔ ∃ g n : M ⟶ N, Through U g ∧ H.map n = 0 ∧ g+n = f := by
  constructor
  · intro h
    obtain ⟨P,hP,a,b,he⟩ := realize I.obj (image_zero Q I h)
    let s := H.preimage (I.project ≫ a)
    let t := H.preimage (b ≫ I.embed)
    refine ⟨s ≫ t,f - (s ≫ t),⟨P,hP,s,t,rfl⟩,?_,add_sub_cancel _ _⟩
    rw [H.map_sub,H.map_comp,H.map_preimage,H.map_preimage,Category.assoc,← Category.assoc a,
      he,Category.id_comp,I.factor,sub_self]
  rintro ⟨g,n,hg,hn,rfl⟩
  rw [RowsZero,H.map_add,hn,add_zero]
  exact kills H Q U kill hg

/-- Contravariant Chow action on Hom(-, L^j). -/
def Vanishes (L : ℕ → C) (r : ℕ) (f : M ⟶ N) : Prop :=
  ∀ j < r, ∀ b : N ⟶ L j, f ≫ b = 0

def Negative (L : ℕ → C) (r : ℕ) : Prop :=
  ∀ P, U P → ∀ j < r, ∀ b : P ⟶ L j, b = 0

theorem through_vanishes {L : ℕ → C} {r : ℕ} (neg : Negative U L r)
    {f : M ⟶ N} (h : Through U f) : Vanishes L r f := by
  obtain ⟨P,hP,a,b,rfl⟩ := h
  intro j hj c
  rw [Category.assoc,neg P hP j hj (b ≫ c)]
  simp

end Nilsson.Motive
