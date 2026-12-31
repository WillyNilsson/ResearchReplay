module

public import Nilsson.MotiveIdeals
public import Mathlib.Algebra.Module.Rat
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Module.Basic

/-! Generic-point test for maps out of a twist of a connected variety.
The geometric data can depend on the correspondence, including the
countable field over which it is defined. -/
@[expose] public section
noncomputable section
namespace Nilsson.Motive
open CategoryTheory

variable {C D R : Type*} [Category C] [Category D] [Category R]
    [Preadditive C] [Preadditive D] [Preadditive R]
    (H : C ⥤ D) (row : D ⥤ R) {P L : C}

/-- One instance of the function-field argument in Lemma point.
G is rational Chow over the function field, K the group after extension.
The chosen point gives the extended generic value. Localization at zero
gives a proper support, and resolution with Gysin factors the map through
a Hodge structure with zero indicated row. -/
structure Point (H : C ⥤ D) (row : D ⥤ R) (P L : C) (u : P ⟶ P) where
  G : Type*
  [group : AddCommGroup G]
  [rat : Module ℚ G]
  K : Type*
  [target : AddCommGroup K]
  extension : G →+ K
  generic : G
  specialize : ∀ a : G, extension a = 0 → ∃ d : ℕ, 0 < d ∧ d • a = 0
  η : P ⟶ L
  evaluate : (P ⟶ L) →+ K
  comparison : extension generic = evaluate (u ≫ η)
  supported : Prop
  localization : generic = 0 → supported
  gysin : supported → ∃ X : D, 𝟙 (row.obj X) = 0 ∧
    ∃ (a : H.obj P ⟶ X) (b : X ⟶ H.obj P), a ≫ b = H.map u

attribute [instance] Point.group Point.rat Point.target

omit [Preadditive D] in
theorem point {u : P ⟶ P} (data : Point H row P L u)
    (hu : ∀ c : P ⟶ L, u ≫ c = 0) : row.map (H.map u) = 0 := by
  have he : data.extension data.generic = 0 := by
    rw [data.comparison,hu,map_zero]
  obtain ⟨d,hd,h⟩ := data.specialize _ he
  have hz : data.generic = 0 := by
    have hh : (d:ℚ) • data.generic = 0 := by rwa [Nat.cast_smul_eq_nsmul]
    have hq : (d:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    rw [← inv_smul_smul₀ hq data.generic,hh,smul_zero]
  obtain ⟨X,hX,a,b,hf⟩ := data.gysin (data.localization hz)
  rw [← hf,row.map_comp,← Category.id_comp (row.map b),hX]
  simp

end Nilsson.Motive
