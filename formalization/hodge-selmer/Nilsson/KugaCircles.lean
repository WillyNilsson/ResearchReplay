module

public import Nilsson.KugaProjection
public import Nilsson.KugaPolarized
public import Nilsson.KugaAngle

/-! The stabilizer theorem from normalized planes, polarization and the
two descriptions by polynomial closure of the generated circles. -/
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
variable (H : Subgroup (CliffordAlgebra Q ≃ₗ[K] CliffordAlgebra Q))
variable (B : Set (Plane Q))
variable {I J : Type*} (N : Submodule K T) (S : I → Submodule K T)
    (p q : J → End K T)

def spins : Set Aut := {a | ∃ E ∈ B, ∃ t : Circle K, spin Q E t = a}

def rotations : Set (T ≃ₗ[K] T) :=
  {g | ∃ E ∈ B, ∃ t : Circle K, rotation Q E t hn = g}

include hn in
theorem spins_act : ∀ a ∈ spins Q B, ∃ g, Action Q a g := by
  rintro a ⟨E,_,t,rfl⟩
  exact ⟨_,spin_action Q E t hn⟩

theorem spins_project :
    projectedSet Q (spins Q B) = rotations Q hn B := by
  ext g
  constructor
  · rintro ⟨a,⟨E,hE,t,rfl⟩,ha⟩
    exact ⟨E,hE,t,Action.unique Q hn _ (spin_action Q E t hn) ha⟩
  · rintro ⟨E,hE,t,rfl⟩
    exact ⟨_,⟨E,hE,t,rfl⟩,spin_action Q E t hn⟩

structure Circles : Prop where
  nonempty : B.Nonempty
  polarized : ∀ E ∈ B, Polarized Q E D.toLinearMap
  adj : ∀ j, Paired Q (p j) (q j)
  source : ∀ a, a ∈ H ↔ Locus (Subgroup.closure (spins Q B)) a
  target : ∀ g, Blocks Q N S p q g ↔ Locus (Subgroup.closure (rotations Q hn B)) g

theorem circle_generators (h : Circles Q hn D H B N S p q) :
    Generators Q D H (Subgroup.closure (spins Q B)) N S p q where
  sign := by
    obtain ⟨E,hE⟩ := h.nonempty
    exact Subgroup.subset_closure (show LinearEquiv.neg K ∈ spins Q B from
      ⟨E,hE,_,sign_spin Q E⟩)
  sym a ha := by
    apply compatible_group Q a _ (spins Q B) _ ha
    rintro u ⟨E,hE,t,rfl⟩
    exact spin_compatible Q E t _ (h.polarized E hE)
  acts a ha := by
    obtain ⟨g,_,hg⟩ := projection_words Q (spins Q B) (spins_act Q hn B) a ha
    exact ⟨g,hg⟩
  adj := h.adj
  source := h.source
  target g := by
    rw [projection_group Q (spins Q B) hn (spins_act Q hn B),spins_project Q hn]
    exact h.target g

theorem four_circles (h : Circles Q hn D H B N S p q) :
    u ∈ H ↔ FixTwo Q u H ∧ diagonal u (fourth Q hn D) = fourth Q hn D :=
  four_generated Q hn u D H _ N S p q (circle_generators Q hn D H B N S p q h)

end Nilsson.Kuga

