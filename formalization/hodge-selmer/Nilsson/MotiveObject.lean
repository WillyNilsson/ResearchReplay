module

public import Nilsson.MotiveDetect

/-! The three conditions of Theorem mot. A motive in U is a twist of an
effective motive. The retract-closure input corresponds to splitting an
idempotent on the untwisted source. -/
@[expose] public section
noncomputable section
namespace Nilsson.Motive
open CategoryTheory

variable {C D R : Type*} [Category C] [Category D] [Category R]
    [Preadditive C] [Preadditive D] [Preadditive R]
    (H : C ⥤ D) [H.Additive] [H.Full] (Q : D ⥤ R) (row : ℕ → D ⥤ R)
    {L : ℕ → C} {B : ℕ → C → Prop} {r : ℕ} {M : C}

def Closed (U : C → Prop) : Prop :=
  ∀ M P, U P → ∀ (i : M ⟶ P) (p : P ⟶ M), i ≫ p = 𝟙 M → U M

/-- Effectivity or a twist condition, whenever it is detected on the
chosen realized objects and those objects supply the requisite summands. -/
theorem split_iff (U : C → Prop) (E : D → Prop)
    (closed : Closed U) (geometric : ∀ M, U M → E (H.obj M))
    (realize : ∀ X, E X → ∃ P, U P ∧ Nonempty (Summand X (H.obj P)))
    (nil : NilKernel H M) : E (H.obj M) ↔ U M := by
  refine ⟨?_,geometric _⟩
  intro he
  obtain ⟨P,hP,⟨a⟩⟩ := realize (H.obj M) he
  obtain ⟨i,p,_,e⟩ := split H nil a.inc a.pr a.split
  exact closed _ _ hP i p e

def NoCycles (L : ℕ → C) (r : ℕ) (M : C) : Prop :=
  ∀ j < r, ∀ b : M ⟶ L j, b = 0

def idImage (M : C) : Image (H.map (𝟙 M)) where
  obj := H.obj M
  project := 𝟙 _
  sectionMap := 𝟙 _
  embed := 𝟙 _
  retract := 𝟙 _
  left := Category.id_comp _
  right := Category.id_comp _
  factor := by rw [H.map_id,Category.id_comp]

/-- Theorem mot, (i) ↔ (ii) and (ii) ↔ (iii), for all cutoffs including zero. -/
theorem mot (U : C → Prop) (closed : Closed U)
    (realize : Realizes H Q U) (kill : Kills H Q U)
    (neg : Negative U L r) (nil : NilKernel H M)
    (simple : RealizesSimple H Q row r B) (points : Points H row L B) :
    (𝟙 (Q.obj (H.obj M)) = 0 ↔ U M) ∧ (U M ↔ NoCycles L r M) := by
  have eq : 𝟙 (Q.obj (H.obj M)) = 0 ↔ U M := by
    refine split_iff H U (fun X => 𝟙 (Q.obj X) = 0) closed kill ?_ nil
    intro X hx
    obtain ⟨P,hP,i,p,e⟩ := realize X hx
    exact ⟨P,hP,⟨⟨i,p,e⟩⟩⟩
  refine ⟨eq,fun h => neg _ h,?_⟩
  intro hv
  have hz : Vanishes L r (𝟙 M) := by
    intro j hj b
    rw [Category.id_comp,hv j hj b]
  have h := detect H Q row simple points _ (idImage H M) hz
  rw [RowsZero,H.map_id,Q.map_id] at h
  exact eq.mp h

end Nilsson.Motive
