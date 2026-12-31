module

public import Nilsson.RecognitionMetric

/-! Tensor recognition over a field of characteristic zero. Only
the geometric stabilizer, an inverse form in two slots, and a
polarizing operator over an ordered extension field are needed. -/
@[expose] public section
noncomputable section
namespace Nilsson.Recognition
open Module LinearMap Matrix

variable {I K A B : Type*} [Field K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B]
variable [Fintype I] [DecidableEq I] {m n : ℕ}

variable (D : Family K I) (G : Matrix I I K)
variable (E : Type*) [Field E] [Algebra K E]
local notation "H" => G.map (algebraMap K E)
variable [LinearOrder E] [IsStrictOrderedRing E]
    (L : Type*) [Field L] [Algebra K L] [IsAlgClosed L] [CharZero K]

/-- Every tensor fixed at all geometric points has a finite expression
over K. Conversely every such expression is fixed, even after scalar
extension. -/
theorem tensor_recognition (hc : Coform D G) (hp : Metric D G E)
    (v : Tensor K I n) :
    GeometricFix D v L ↔ Expression D G v := by
  constructor
  · exact recognition D G L (Coform.perfect D G hc)
      (metric_restricted D G E hc hp) v
  · intro hx g hg
    exact fixed_expression D G L g hg (Coform.isometry D G L hc g hg) v hx

/-- Recognition for a representation of another group on the same
coordinate vector space. Only the implication for geometric points is
required for the forward direction. -/
theorem group_recognition {Γ : Type*} (ρ : Γ → Matrix I I L)
    (hc : Coform D G) (hp : Metric D G E)
    (hfix : ∀ a, Fix D (ρ a))
    (himage : ∀ g : Matrix I I L, Fix D g → ∃ a, ρ a = g)
    (v : Tensor K I n) :
    (∀ a, power (ρ a) n *ᵥ base L v = base L v) ↔ Expression D G v := by
  rw [← tensor_recognition D G E L hc hp]
  constructor
  · intro h g hg
    obtain ⟨a,rfl⟩ := himage g hg
    exact h a
  · intro h a
    exact h _ (hfix a)

end Nilsson.Recognition

