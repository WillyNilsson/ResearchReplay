module

public import Nilsson.MotiveSummand

/-! Vanishing on small Chow groups detects vanishing on low Hodge rows. -/
@[expose] public section
noncomputable section
namespace Nilsson.Motive
open CategoryTheory

universe u v
variable {C D R : Type*} [Category C] [Category D] [Category R]
    [Preadditive C] [Preadditive R] {M N P : C}
    {X Y U V : D}

/-- Sandwich a map between arrows from and to a test source. -/
theorem Image.sandwich {f : X ⟶ Y} (I : Image f) (S : Summand U I.obj)
    (T : Summand U V) :
    ∃ (a : V ⟶ X) (b : Y ⟶ V), T.inc ≫ (a ≫ f ≫ b) ≫ T.pr = 𝟙 U := by
  refine ⟨T.pr ≫ S.inc ≫ I.sectionMap,I.retract ≫ S.pr ≫ T.inc,?_⟩
  simp only [Category.assoc]
  rw [← Category.assoc T.inc T.pr,T.split,Category.id_comp,Category.comp_id,
      ← Category.assoc f I.retract,← Category.assoc I.sectionMap,I.cut,Category.id_comp,S.split]

theorem Vanishes.sandwich {L : ℕ → C} {r : ℕ} {f : M ⟶ N}
    (h : Vanishes L r f) (a : P ⟶ M) (b : N ⟶ P) :
    Vanishes L r (a ≫ f ≫ b) := by
  intro j hj c
  rw [Category.assoc,Category.assoc,h _ hj (b ≫ c)]
  simp

/-- All point data are restricted to the test objects B(j). -/
def Points (H : C ⥤ D) (row : ℕ → D ⥤ R) (L : ℕ → C) (B : ℕ → C → Prop) : Prop :=
  ∀ j P, B j P → ∀ u : P ⟶ P, Nonempty (Point.{_,_,_,u,v} H (row j) P (L j) u)

variable (H : C ⥤ D) [H.Full] (Q : D ⥤ R) (row : ℕ → D ⥤ R)
    {L : ℕ → C} {B : ℕ → C → Prop} {r : ℕ}

/-- Proposition detect. No injectivity of Chow realization is assumed. -/
theorem detect (realize : RealizesSimple H Q row r B) (points : Points H row L B)
    (f : M ⟶ N) (I : Image (H.map f)) (h : Vanishes L r f) : RowsZero H Q f := by
  by_contra hn
  have he : 𝟙 (Q.obj I.obj) ≠ 0 := by
    intro hz
    apply hn
    rw [RowsZero,← I.factor,Q.map_comp,← Category.id_comp (Q.map I.embed),hz]
    simp
  obtain ⟨j,hj,U,_,hu,⟨S⟩,P,hP,⟨T⟩⟩ := realize.choose I.obj he
  obtain ⟨a,b,hab⟩ := I.sandwich S T
  let u := H.preimage a ≫ f ≫ H.preimage b
  have hs : T.inc ≫ H.map u ≫ T.pr = 𝟙 U := by
    rw [show H.map u = a ≫ H.map f ≫ b by
      unfold u
      rw [H.map_comp,H.map_comp,H.map_preimage,H.map_preimage]]
    exact hab
  obtain ⟨data⟩ := points j P hP u
  have hz := point H (row j) data ((h.sandwich (H.preimage a) (H.preimage b)) j hj)
  apply hu
  rw [← (row j).map_id,← hs,(row j).map_comp,(row j).map_comp,hz]
  simp

end Nilsson.Motive
