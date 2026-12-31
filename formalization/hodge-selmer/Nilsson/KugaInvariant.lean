module

public import Nilsson.KugaOrdinary

/-! Testing by the two slots and the trace projector is equivalent
to testing against every polynomial invariant of the spin circles. -/
@[expose] public section
noncomputable section
namespace Nilsson.Kuga
open CliffordAlgebra Module LinearMap

variable {K T : Type*} [Field K] [CharZero K] [AddCommGroup T] [Module K T]
    [FiniteDimensional K T] (Q : QuadraticForm K T) (hn : Regular Q)

local notation "C" => CliffordAlgebra Q
local notation "Aut" => (C ≃ₗ[K] C)

variable (u v : CliffordAlgebra Q ≃ₗ[K] CliffordAlgebra Q)

variable (D : CliffordAlgebra Q ≃ₗ[K] Dual K (CliffordAlgebra Q))
open MatrixClosure
attribute [local instance] finite
open scoped TensorProduct
variable (B : Set (Plane Q))
variable {I J : Type*} (N : Submodule K T) (S : I → Submodule K T)
    (p q : J → End K T)

variable {W : Type*} [AddCommGroup W] [Module K W]
    (ρ : MatrixClosure.GL K (CliffordAlgebra Q) →* MatrixClosure.GL K W)

def Invariant (z : W) : Prop := ∀ E ∈ B, ∀ t : Circle K, ρ (spin Q E t) z = z

def Tests : Prop := CircleTwo Q u B ∧ diagonal u (fourth Q hn D) = fourth Q hn D

theorem test_generators (hp : ∀ E ∈ B, Polarized Q E D.toLinearMap)
    (E : Plane Q) (hE : E ∈ B) (t : Circle K) : Tests Q hn (spin Q E t) D B := by
  refine ⟨fun _ hz => hz E hE t,?_⟩
  have hc := spin_compatible Q E t D.toLinearMap (hp E hE)
  apply (four_fix D _ hc.polar _).mpr
  exact (tensor_fix Q hn _).mpr (Action.fix Q hn _ (spin_action Q E t hn))

theorem test_recognition [IsAlgClosed K] (h : OrthogonalInput Q D B N S p q)
    (hρ : PolynomialAction ρ) (z : W) :
    Invariant Q B ρ z ↔ ∀ a : Aut, Tests Q hn a D B → ρ a z = z := by
  constructor
  · intro hz a ha
    apply fixes_closure ρ (spins Q B) z hρ _ a ((four_ordinary Q hn a D B N S p q h).mpr ha)
    rintro a ⟨E,hE,t,rfl⟩
    exact hz E hE t
  · intro he E hE t
    exact he _ (test_generators Q hn D B h.polarized E hE t)

end Nilsson.Kuga

