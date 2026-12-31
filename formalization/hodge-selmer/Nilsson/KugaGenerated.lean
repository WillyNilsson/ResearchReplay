module

public import Nilsson.KugaSpan

/-! Recognition from a generating set. The only image comparison is
now between the polynomial closure of the prescribed orthogonal
generators and the block equations. -/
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
variable (U : Set (CliffordAlgebra Q ≃ₗ[K] CliffordAlgebra Q))
variable {I J : Type*} (N : Submodule K T) (S : I → Submodule K T)
    (p q : J → End K T)

def projectedSet : Set (T ≃ₗ[K] T) := {g | ∃ v ∈ U, Action Q v g}

structure Generators : Prop where
  sign : LinearEquiv.neg K ∈ U
  sym : ∀ a ∈ U, Compatible Q a D.toLinearMap
  acts : ∀ a ∈ U, ∃ g, Action Q a g
  adj : ∀ j, Paired Q (p j) (q j)
  source : ∀ a, a ∈ H ↔ Locus U a
  target : ∀ g, Blocks Q N S p q g ↔ Locus (projectedSet Q U) g

include hn in
theorem generated_dense (r : Generators Q D H U N S p q) :
    DenseData Q D H N S p q := by
  have he (v) (hv : v ∈ U) : v ∈ H :=
    (r.source v).mpr (MatrixClosure.basic _ _ hv)
  have hc (v) (hv : v ∈ H) : Compatible Q v D.toLinearMap :=
    symmetries Q v D U ((r.source v).mp hv) r.sym
  refine ⟨?_,he _ r.sign,hc,?_,r.adj,?_,?_⟩
  · intro v hv
    apply (r.source v).mpr
    intro f hf hz
    exact hv f hf (fun a ha => (r.source a).mp ha f hf hz)
  · intro v hv
    have h := normal_closure Q hn v D U ((r.source v).mp hv) r.sym r.acts
    exact ⟨_,action Q hn v h⟩
  · rintro g ⟨v,hv,ha⟩
    apply (r.target g).mpr
    have hr (a) (h : a ∈ U) : ∃ f, Rel Q D a f := by
      obtain ⟨f,hf⟩ := r.acts a h
      exact ⟨f,r.sym a h,hf⟩
    have e := image_locus (Rel Q D) (projection_poly Q hn D) U hr
      ((r.source v).mp hv) (show Rel Q D v g from ⟨hc v hv,ha⟩)
    exact MatrixClosure.monotone _ g (by rintro f ⟨a,h,hf⟩; exact ⟨a,h,hf.2⟩) e
  · intro g hg
    apply MatrixClosure.monotone (projectedSet Q U) g _ ((r.target g).mp hg)
    rintro f ⟨a,h,hf⟩
    exact ⟨a,he _ h,hf⟩

theorem four_generated (r : Generators Q D H U N S p q) :
    u ∈ H ↔ FixTwo Q u H ∧ diagonal u (fourth Q hn D) = fourth Q hn D :=
  four_dense Q hn u D H N S p q (generated_dense Q hn D H U N S p q r)

end Nilsson.Kuga
