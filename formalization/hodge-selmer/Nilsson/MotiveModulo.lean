module

public import Nilsson.MotiveIdeals

/-! Composition and equality modulo maps through a sum-closed class.
Only the inclusion and projection identities for a binary sum are needed. -/
@[expose] public section
noncomputable section
namespace Nilsson.Motive
open CategoryTheory

variable {C : Type*} [Category C] [Preadditive C] {M N P : C}
    {U : C → Prop}

structure Sums (U : C → Prop) : Prop where
  exists_obj : ∃ P, U P
  pair : ∀ P Q, U P → U Q → ∃ W, U W ∧
    ∃ (i : P ⟶ W) (j : Q ⟶ W) (p : W ⟶ P) (q : W ⟶ Q),
      i ≫ p = 𝟙 _ ∧ j ≫ q = 𝟙 _ ∧ i ≫ q = 0 ∧ j ≫ p = 0

theorem through_zero (s : Sums U) : Through U (0 : M ⟶ N) := by
  obtain ⟨P,hP⟩ := s.exists_obj
  exact ⟨P,hP,0,0,by simp⟩

theorem Through.add (s : Sums U) {f g : M ⟶ N} (hf : Through U f) (hg : Through U g) :
    Through U (f+g) := by
  obtain ⟨P,hP,a,b,rfl⟩ := hf
  obtain ⟨Q,hQ,c,d,rfl⟩ := hg
  obtain ⟨W,hW,i,j,p,q,e₁,e₂,e₃,e₄⟩ := s.pair P Q hP hQ
  refine ⟨W,hW,a ≫ i + c ≫ j,p ≫ b + q ≫ d,?_⟩
  simp only [Preadditive.add_comp,Preadditive.comp_add,Category.assoc]
  rw [← Category.assoc i p,← Category.assoc i q,← Category.assoc j p,← Category.assoc j q,
    e₁,e₂,e₃,e₄]
  simp

theorem Through.neg {f : M ⟶ N} (hf : Through U f) : Through U (-f) := by
  obtain ⟨P,hP,a,b,rfl⟩ := hf
  exact ⟨P,hP,-a,b,Preadditive.neg_comp _ _⟩

/-- Equality in the additive quotient by the Lefschetz ideal. -/
def Mod (U : C → Prop) (f g : M ⟶ N) : Prop := Through U (f-g)

namespace Mod
variable {f g a : M ⟶ N} {i j : N ⟶ P}

theorem refl (s : Sums U) (f : M ⟶ N) : Mod U f f := by
  rw [Mod,sub_self]
  exact through_zero s

theorem symm (e : Mod U f g) : Mod U g f := by
  rw [Mod,← neg_sub]
  exact Through.neg e

theorem trans (s : Sums U) (e : Mod U f g) (e' : Mod U g a) : Mod U f a := by
  rw [Mod,← sub_add_sub_cancel f g a]
  exact Through.add s e e'

theorem comp (s : Sums U) (e : Mod U f g) (e' : Mod U i j) :
    Mod U (f ≫ i) (g ≫ j) := by
  rw [Mod,← sub_add_sub_cancel _ (g ≫ i) _,← Preadditive.sub_comp,← Preadditive.comp_sub]
  exact Through.add s (Through.post e i) (Through.pre e' g)

theorem zero_iff : Mod U f 0 ↔ Through U f := by rw [Mod,sub_zero]

end Mod
end Nilsson.Motive
