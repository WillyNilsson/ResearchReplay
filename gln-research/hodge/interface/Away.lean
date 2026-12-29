import Challenge
import Statement

/-!
Specialize the GLn specifications away from the coefficient prime.
Willy Nilsson, with substantial AI assistance. Research draft. No priority claim.

The default Challenge import contains placeholders. The specification of our
conclusion is isolated in Statement.lean, which imports mathlib alone.
-/

set_option autoImplicit false
namespace DoubleCover
open MainClauses.ArithmeticGeometry

/-- All specialized period constructions are internal to the two inputs. -/
theorem awayOfClauses
    (arithmetic : GlobalDeRham.ArithmeticRepresentationsAreDeRham)
    (weights : ∀ (F : Type) [Field F] [NumberField F],
      DescentOverNumberFields.WeightMonodromy F
        DescentOverNumberFields.AtEveryPlace) :
    AwayStatement := by
  intro F E _ _ _ _ ℓ _ j w r ρ S P hc hram hpoly hint hpure hss v hv u hu huv g hg
  have hd := arithmetic F E ℓ j w r ρ S P hc hpoly hint hpure hss
  have hgeom : Model.Geometric ρ := ⟨hc, hram, hd⟩
  have hlocal := ((weights F).geometric ℓ r ρ hgeom).2 hss
  obtain ⟨_, _, _, h⟩ := hlocal.1 v hv u hu huv
  exact (h g hg).2

/-- With the Challenge import the two supplied statements are assumptions. -/
theorem away : AwayStatement :=
  awayOfClauses Results.arithmetic_representations_de_rham.1
    Results.weight_monodromy_theorem.2.2.2

#print axioms DoubleCover.awayOfClauses
#print axioms DoubleCover.away
end DoubleCover
