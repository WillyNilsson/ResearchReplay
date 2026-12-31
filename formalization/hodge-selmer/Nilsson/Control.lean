module

public import Nilsson.Density
import Mathlib.Tactic.Abel

/-!
# Alternating controls in Lemma `lem:ramsey`

Each component is a space of alternating bilinear forms. The varying
subspace consists of controls annihilating the selected vectors.
-/

@[expose] public section
noncomputable section
namespace Nilsson.Obstruction

/-- Alternating bilinear forms on the binary vector space `E`. -/
def AltSpace (E : Type*) [AddCommGroup E] [Module F E] : Submodule F (Form F E) where
  carrier := {A | ∀ x, A x x = 0}
  zero_mem' := fun _ => rfl
  add_mem' := by
    intro A B hA hB x
    rw [LinearMap.add_apply, LinearMap.add_apply, hA x, hB x, add_zero]
  smul_mem' := by
    intro c A hA x
    rw [LinearMap.smul_apply, LinearMap.smul_apply, hA x, smul_zero]

instance altAddCommGroup (E : Type*) [AddCommGroup E] [Module F E] :
    AddCommGroup ↥(AltSpace E) := Submodule.addCommGroup (R := F) (M := Form F E) (AltSpace E)

variable {I : Type*} (D W : I → Type*) [∀ i, AddCommGroup (W i)] [∀ i, Module F (W i)]

abbrev Controls := ∀ i, AltSpace (W i)

def allowed (v : ∀ i, D i → W i) : Submodule F (Controls W) where
  carrier := {A | ∀ i j t, (A i).val (v i j) t = 0}
  zero_mem' := fun _ _ _ => rfl
  add_mem' := by
    intro A B hA hB i j t
    change (A i).val (v i j) t + (B i).val (v i j) t = 0
    rw [hA, hB, add_zero]
  smul_mem' := by
    intro c A hA i j t
    change c • (A i).val (v i j) t = 0
    rw [hA, smul_zero]

variable [DecidableEq I]

/-- Insert the alternating part of a bilinear form at one coordinate. -/
def insertForm (i : I) : Form F (W i) →ₗ[F] Controls W :=
  (LinearMap.single F (fun a => ↥(AltSpace (W a))) i).comp
    ({
      toFun := fun B => ⟨B + B.flip, fun x => twice (B x x)⟩
      map_add' := by
        intro A B
        apply Subtype.ext
        ext x y
        change A x y + B x y + (A y x + B y x) =
          A x y + A y x + (B x y + B y x)
        abel
      map_smul' := by
        intro c B
        apply Subtype.ext
        ext x y
        exact (smul_add c (B x y) (B y x)).symm } : Form F (W i) →ₗ[F] ↥(AltSpace (W i)))

theorem insertForm_apply (i : I) (D : Form F (W i)) (x y : W i) :
    ((insertForm W i D) i).val x y = D x y + D y x := by
  rw [insertForm, LinearMap.comp_apply, LinearMap.single_apply, Pi.single_eq_same]
  rfl

theorem insertForm_other (i k : I) (hne : k ≠ i) (B : Form F (W i)) :
    insertForm W i B k = 0 := by
  rw [insertForm, LinearMap.comp_apply, LinearMap.single_apply, Pi.single_eq_of_ne hne]

theorem insertForm_mem (v : ∀ i, D i → W i) (i : I) (B : Form F (W i))
    (h : ∀ j t, B (v i j) t = 0) (h' : ∀ j t, B t (v i j) = 0) :
    insertForm W i B ∈ allowed D W v := by
  intro k j t
  by_cases hk : k = i
  · subst k
    rw [insertForm_apply, h j t, h' j t, add_zero]
  · rw [insertForm_other W i k hk]
    rfl

section Instances

variable [Fintype I] [∀ i, Fintype (W i)]

example : AddCommGroup (Controls W) := inferInstance
example : Module F (Controls W) := inferInstance
example : FiniteDimensional F (Controls W) := inferInstance

end Instances

end Nilsson.Obstruction
end
