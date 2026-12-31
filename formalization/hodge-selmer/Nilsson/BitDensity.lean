module

public import Nilsson.BitCriterion
public import Nilsson.BitMatrix
import Mathlib.Tactic.Ring

/-! Exact numerator of eq:bitdensity, directly for a symmetric
second matrix D and the characteristic polynomial of −A⁻¹D. -/

@[expose] public section
noncomputable section
namespace Nilsson.Bit
open Matrix Polynomial Module
open scoped Classical

variable {k ι : Type*} [Field k] [Fintype ι] [DecidableEq ι]

def matrixTest (A D : Matrix ι ι k) := D.IsSymm ∧
  ∃ (t : k) (p : k[X]), p.Monic ∧ Irreducible p ∧ p.natDegree = 3 ∧
    (-A⁻¹ * D).charpoly = (X-C t)*p ∧
      ∃ (z : ι → k), z ≠ 0 ∧ (-A⁻¹ * D) *ᵥ z = t • z ∧
        IsSquare ((-A⁻¹ * D).charpoly.derivative.eval t * (z ⬝ᵥ (A *ᵥ z)))

variable (A : Matrix ι ι k) (S : (ι → k) ≃ₗ[k] Split.V k)
    (hs : ∀ x y, x ⬝ᵥ (A *ᵥ y) = Split.pair (S x) (S y))

include hs

theorem transfer (D : Matrix ι ι k) :
    matrixTest A D ↔ test (coordinates A S hs D) := by
  rw [matrixTest,test,coordinates_symmetric A S hs,coordinates_poly]
  constructor
  · rintro ⟨sym,t,p,mon,irr,deg,h,z,ne,hz,he⟩
    refine ⟨sym,t,p,mon,irr,deg,h,S z,?_,?_,?_⟩
    · exact fun hz => ne (S.injective (hz.trans S.map_zero.symm))
    · rw [coordinates_act,hz,map_smul]
    rwa [← hs]
  rintro ⟨sym,t,p,mon,irr,deg,h,w,ne,hw,he⟩
  obtain ⟨z,rfl⟩ := S.surjective w
  refine ⟨sym,t,p,mon,irr,deg,h,z,fun hz => ne (hz ▸ S.map_zero),?_,?_⟩
  · rw [coordinates_act,← map_smul] at hw
    exact S.injective hw
  rwa [hs]

theorem matrix_count [Finite k] (odd : (2 : k) ≠ 0) :
    6 * Nat.card {D // matrixTest A D} =
      Nat.card k ^ 4 * (Nat.card k ^ 2 - 1)^3 := by
  let e := (coordinates A S hs).subtypeEquiv (p := matrixTest A) (q := test)
    (transfer A S hs)
  rw [Nat.card_congr e,operator_count odd]

end Nilsson.Bit
end
