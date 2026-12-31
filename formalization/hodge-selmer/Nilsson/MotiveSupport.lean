module

public import Nilsson.MotiveObject

/-! A supported Chow projector for an arbitrary realized summand of high
coniveau, keeping the final lifted correspondence fixed. -/
@[expose] public section
noncomputable section
namespace Nilsson.Motive
open CategoryTheory

variable {C D R : Type*} [Category C] [Category D] [Category R]
    [Preadditive C] [Preadditive D] [Preadditive R]
    (H : C ⥤ D) [H.Additive] [H.Full] (Q : D ⥤ R)
    {M : C} {X Y : D} {U : C → Prop}

omit [Preadditive D] in
theorem Summand.projector (S : Summand X Y) : IsIdempotentElem (End.of (S.pr ≫ S.inc)) := by
  apply End.ext
  change (S.pr ≫ S.inc) ≫ S.pr ≫ S.inc = S.pr ≫ S.inc
  rw [Category.assoc,← Category.assoc S.inc,S.split,Category.id_comp]

/-- Proposition supported. U can be taken to consist of sums of the
specified twisted abelian motives. Every map used on the output side
is one fixed lift of the Hodge projection followed by the inclusion. -/
theorem supported_summand (realize : Realizes H Q U) (nil : NilKernel H M)
    (S : Summand X (H.obj M)) (h : 𝟙 (Q.obj X) = 0) :
    ∃ P, U P ∧ ∃ (T : Summand X (H.obj P)) (a : M ⟶ P) (b : P ⟶ M),
      b = H.preimage (T.pr ≫ S.inc) ∧ IsIdempotentElem (End.of (a ≫ b)) ∧
      H.map (a ≫ b) = S.pr ≫ S.inc := by
  obtain ⟨P,hP,i,p,e⟩ := realize X h
  let T : Summand X (H.obj P) := ⟨i,p,e⟩
  let b := H.preimage (p ≫ S.inc)
  have he : (S.pr ≫ i) ≫ H.map b = S.pr ≫ S.inc := by
    rw [H.map_preimage,Category.assoc,← Category.assoc i,e,Category.id_comp]
  obtain ⟨a,ha,hb⟩ := supported H nil (S.pr ≫ i) b (by rw [he]; exact S.projector)
  exact ⟨P,hP,T,a,b,rfl,ha,hb.trans he⟩

end Nilsson.Motive
