module

public import Nilsson.KugaCMRecover

/-! The stabilizer assertion in Theorem thm:one. The hypotheses on the
orthogonal image express the real and CM alternatives of Zarhin's
classification. Neither involves the trace projector or its stabilizer. -/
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

variable {I J : Type*} (N : Submodule K T) (S : I → Submodule K T)
    (p q : J → End K T)

/-- Description of the image on the quadratic space after scalar extension.
One index type may be empty. -/
def Blocks (g : T ≃ₗ[K] T) : Prop :=
  (∀ t, Q (g t) = Q t) ∧ (∀ t ∈ N, g t = t) ∧
  (∀ i, Oriented (S i) g) ∧ (∀ j, Stable (p j) g ∧ Stable (q j) g)

/-- Includes the projection and lifting input for the candidate group,
together with the weight-one sign and the three structural symmetries. -/
structure Data : Prop where
  nz : P ≠ 0
  neg : LinearEquiv.neg K ∈ H
  sym : ∀ v ∈ H, Compatible Q v P
  proj : Projects Q H
  adj : ∀ j, Paired Q (p j) (q j)
  image : ∀ g, Image Q H g ↔ Blocks Q N S p q g

theorem stabilizer (d : Data Q P H N S p q) :
    u ∈ H ↔ (∀ x y, P (u x) (u y) = P x y) ∧ DoubleComm Q u H ∧ Fix Q hn u := by
  constructor
  · intro hu
    obtain ⟨g,ha⟩ := d.proj u hu
    exact ⟨(d.sym u hu).polar,fun _ hf => hf u hu,Action.fix Q hn u ha⟩
  rintro ⟨hp,hc,hf⟩
  obtain ⟨g,⟨ha,hg⟩,_⟩ := (recognize Q hn u).mp hf
  have hc' := DoubleComm.compatible Q u P H d.sym hc hp
  apply lift_mem Q hn u P H d.nz hc' d.neg ha
  have hB : Blocks Q N S p q g := by
    refine ⟨hg,?_,?_,?_⟩
    · intro t ht
      exact vector Q hn u H g d.proj hc ha (fun f e => ((d.image f).mp e).2.1 t ht)
    · intro i
      exact subspace Q u H g (S i) d.proj hc ha
        (fun f e => ((d.image f).mp e).2.2.1 i)
    · intro j
      exact cm_recover Q hn (p j) (q j) g H u (d.adj j) d.proj hc ha
        (fun f e => ((d.image f).mp e).2.2.2 j)
  obtain ⟨v,hv,hv'⟩ := (d.image g).mpr hB
  exact ⟨v,hv,d.sym v hv,hv'⟩

end Nilsson.Kuga
