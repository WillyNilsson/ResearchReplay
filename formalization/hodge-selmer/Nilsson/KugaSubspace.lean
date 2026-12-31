module

public import Nilsson.KugaCommute
public import Nilsson.KugaVolume

/-! Any vector fixed by the orthogonal image remains fixed by the
projector stabilizer. The same holds for any subspace whose volume
is fixed, with determinant one on that subspace. -/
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

def Projects : Prop := ∀ v ∈ H, ∃ g : T ≃ₗ[K] T, Action Q v g

def Image (g : T ≃ₗ[K] T) : Prop := ∃ v ∈ H, Action Q v g

variable (g : T ≃ₗ[K] T) (S : Submodule K T)

include hn in
theorem vector (proj : Projects Q H) (hu : DoubleComm Q u H) (ha : Action Q u g)
    {t : T} (ht : ∀ f, Image Q H f → f t = t) : g t = t := by
  apply Action.fixes_vector Q hn u H g hu ha
  intro v hv x
  obtain ⟨f,hf⟩ := proj v hv
  rw [Action.intertwine Q v hf,ht f ⟨v,hv,hf⟩]

theorem subspace (proj : Projects Q H) (hu : DoubleComm Q u H) (ha : Action Q u g)
    (hs : ∀ f, Image Q H f → Oriented S f) : Oriented S g := by
  let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  let b := Module.finBasis K S
  let z := (equivExterior Q).symm (volume S b)
  have he (f : T ≃ₗ[K] T) (hf : ∀ t, Q (f t) = Q t) :
      lift Q f hf z = z ↔ Oriented S f := by
    unfold z
    rw [natural_symm,(equivExterior Q).symm.injective.eq_iff,volume_iff]
  apply (he g (Action.orthogonal Q u ha)).mp
  apply Action.fixed Q u H g _ hu ha
  intro v hv x
  obtain ⟨f,hf⟩ := proj v hv
  have hp := Action.orthogonal Q v hf
  rw [Action.mul Q v f hp hf,(he f hp).mpr (hs f ⟨v,hv,hf⟩)]

end Nilsson.Kuga
