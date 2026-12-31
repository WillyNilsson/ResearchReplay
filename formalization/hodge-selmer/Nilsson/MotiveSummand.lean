module

public import Nilsson.MotivePoint
public import Mathlib.Data.Nat.Find

/-! Extract a simple Hodge summand of exact coniveau below the row cutoff.
The effective realization condition is only used on that summand. -/
@[expose] public section
noncomputable section
namespace Nilsson.Motive
open CategoryTheory

variable {C D R : Type*} [Category C] [Category D] [Category R]
    [Preadditive R] (H : C ⥤ D) (Q : D ⥤ R) (row : ℕ → D ⥤ R)
    {X Y : D}

structure Summand (X Y : D) where
  inc : X ⟶ Y
  pr : Y ⟶ X
  split : inc ≫ pr = 𝟙 X

theorem Summand.zero (S : Summand X Y) (hz : 𝟙 (Q.obj Y) = 0) : 𝟙 (Q.obj X) = 0 := by
  rw [← Q.map_id,← S.split,Q.map_comp,← Category.id_comp (Q.map S.pr),hz]
  simp

/-- Input on effective Hodge structures. The quotient detects rows below
r. Semisimplicity supplies a simple constituent carrying a nonzero row.
Untwisting at the first row yields a summand on one connected source. -/
structure RealizesSimple (H : C ⥤ D) (Q : D ⥤ R) (row : ℕ → D ⥤ R)
    (r : ℕ) (B : ℕ → C → Prop) where
  simple : D → Prop
  low : ∀ X, 𝟙 (Q.obj X) ≠ 0 → ∃ j < r, 𝟙 ((row j).obj X) ≠ 0
  constituent : ∀ X j, 𝟙 ((row j).obj X) ≠ 0 →
    ∃ U, simple U ∧ 𝟙 ((row j).obj U) ≠ 0 ∧ Nonempty (Summand U X)
  effective : ∀ U, simple U → ∀ j, 𝟙 ((row j).obj U) ≠ 0 →
    (∀ i < j, 𝟙 ((row i).obj U) = 0) →
    ∃ P, B j P ∧ Nonempty (Summand U (H.obj P))

variable {H Q row} {r : ℕ} {B : ℕ → C → Prop}

theorem RealizesSimple.choose (T : RealizesSimple H Q row r B) (X : D)
    (h : 𝟙 (Q.obj X) ≠ 0) :
    ∃ j < r, ∃ U, T.simple U ∧ 𝟙 ((row j).obj U) ≠ 0 ∧ Nonempty (Summand U X) ∧
      ∃ P, B j P ∧ Nonempty (Summand U (H.obj P)) := by
  classical
  have he := T.low X h
  let j := Nat.find he
  obtain ⟨hj,hj'⟩ := Nat.find_spec he
  obtain ⟨U,hu,hv,⟨a⟩⟩ := T.constituent X j hj'
  refine ⟨j,hj,U,hu,hv,⟨a⟩,T.effective U hu _ hv ?_⟩
  intro i hi
  apply a.zero
  by_contra hn
  exact Nat.find_min he hi ⟨lt_trans hi hj,hn⟩

end Nilsson.Motive
