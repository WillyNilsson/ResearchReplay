module

public import Nilsson.ShaKummerGalois

/-! The finite Galois form of the Shapiro and Kummer step in
the proof of thm:shabase. -/

@[expose] public section
noncomputable section
namespace Nilsson.ShaBase.Action
open IntermediateField Module
open scoped Classical

variable {E k L : Type*} [AddCommGroup E] [Module F E] [Fintype E]
  [Field k] [Field L] [Algebra k L] [FiniteDimensional k L] [IsGalois k L]
  {M : Plane E} (A : Action Gal(L/k) M) (x y : Gal(L/k) → E) (γ : Gal(L/k) → F)
  (hx : A.Cocycle x) (hy : A.Cocycle y) (hγ : A.Gamma x y γ)
  (fixed : ∀ z, (∀ g, A.ρ g z = z) → z = 0)
  (hi : LinearIndependent F ![A.cls x hx,A.cls y hy]) (hn : (-1 : L) ≠ 1)

include hx hy hγ fixed hi

theorem quartic_kummer :
    ∃ u : E → L, (∀ t, u t ≠ 0) ∧ A.Lift x y γ (Kummer.galois k L hn) u ∧
      ∀ a : E, let B := fixedField (A.stab x hx a)
        finrank k B = 4 ∧
        ∃ α : B, (α : L) = u a ^ 2 ∧ α ≠ 0 ∧ IsSquare (Algebra.norm k α) ∧
          (∀ c : k, ∀ z : B, α ≠ algebraMap k B c * z ^ 2) ∧
          ∀ g : Gal(L/k), g (α : L) = u (A.roots x g a) ^ 2 := by
  have ht := A.transitive x hx fixed (show A.cls x hx ≠ 0 from hi.ne_zero 0)
  obtain ⟨u,ne,hu⟩ := A.lift_exists x y γ hx hy hγ (Kummer.galois k L hn) 0 (ht 0)
  refine ⟨u,ne,hu,fun a => ?_⟩
  choose s hs using ht a
  let α : fixedField (A.stab x hx a) := ⟨_,hu.fixed_sq hx a⟩
  obtain ⟨b,hb⟩ := hu.norm_sq hx a (ht a) α rfl
  refine ⟨A.quartic x hx a s hs,α,rfl,?_,⟨b,hb.trans (pow_two b)⟩,
    hu.no_scalar ne hx hy hγ fixed hi a α rfl,fun g => hu.square g a⟩
  intro h
  exact pow_ne_zero 2 (ne a) (congrArg Subtype.val h)

end Nilsson.ShaBase.Action
end
