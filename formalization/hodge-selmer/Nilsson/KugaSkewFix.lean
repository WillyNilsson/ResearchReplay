module

public import Nilsson.KugaSkew
public import Nilsson.KugaSubspace

/-! Any skew operator invariant for the orthogonal image remains
invariant for the projector stabilizer. -/
@[expose] public section
noncomputable section
namespace Nilsson.Kuga
open CliffordAlgebra Module LinearMap

variable {K T : Type*} [Field K] [CharZero K] [AddCommGroup T] [Module K T]
    [FiniteDimensional K T] (Q : QuadraticForm K T) (hn : Regular Q)

local notation "C" => CliffordAlgebra Q
local notation "Aut" => (C ≃ₗ[K] C)

variable (u v : CliffordAlgebra Q ≃ₗ[K] CliffordAlgebra Q)

variable (P : LinearMap.BilinForm K (CliffordAlgebra Q))
variable (H : Subgroup (CliffordAlgebra Q ≃ₗ[K] CliffordAlgebra Q))

include hn in
theorem commute_skew (g : T ≃ₗ[K] T) (A : End K T) (hs : Skew Q A)
    (proj : Projects Q H) (hu : DoubleComm Q u H) (ha : Action Q u g)
    (hc : ∀ f, Image Q H f → ∀ t, f (A t) = A (f t)) :
    ∀ t, g (A t) = A (g t) := by
  let b := Module.finBasis K T
  have hg := Action.orthogonal Q u ha
  apply bivector_detect Q hn b A g hg hs
  apply Action.fixed Q u H g hg hu ha
  intro v hv x
  obtain ⟨f,hf⟩ := proj v hv
  have hp := Action.orthogonal Q v hf
  rw [Action.mul Q v f hp hf,bivector_invariant Q hn b A f hp (hc f ⟨v,hv,hf⟩)]

end Nilsson.Kuga
