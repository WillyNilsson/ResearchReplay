module

public import Nilsson.FourSharpCubic
public import Nilsson.FourSharpField
public import Nilsson.FourSharpPairSum
public import Nilsson.FourSharpMonomial
public import Nilsson.FourSharpOrbit
public import Nilsson.FourSharpSupport
public import Nilsson.FourSharpProjection
public import Nilsson.FourSharpReflection

/-! # The combined large-normal-closure implication -/

@[expose] public section
noncomputable section
namespace Nilsson.FourSharp.Lattice.Data

open Module
open scoped Classical

variable {I J G K W D : Type*} [Fintype I] [Group G] [Field K] [CharZero K]
    [AddCommGroup W] [Module K W] [Fintype D]

/-- Embeddings of a Galois field identify with the regular G-set.
Subgroups H are the restrictions of the Galois groups fixing the
respective normal closures of fields in the allowed list. -/
theorem normal_closure (B : Data I J) (hy : B.Y = ⊤)
    {A : Inducing G K D} (C : Cubic A) (u : Basis D K W)
    (σ : Emb I ≃ G) (hbar : ∀ i, σ (i,true) = C.c * σ (i,false))
    (H : J → Subgroup G) (normal : ∀ j, (H j).Normal)
    (refines : ∀ j g, g ∈ H j → ∀ e, B.same j e (σ.symm (g * σ e))) :
    ∃ j, B.d ≤ B.rank j ∧ H j = ⊥ := by
  let ρ := A.representation u
  let v := fun e => ρ (σ e) (u A.o)
  let τ := fun g : G => σ.trans ((Equiv.mulLeft g).trans σ.symm)
  have hv : ∃ i, v (i,false) ≠ 0 := by
    refine ⟨(σ.symm 1).1,?_⟩
    exact (map_ne_zero_iff _ (ρ _).injective).mpr (u.ne_zero _)
  have odd (i) : v (i,true) = -v (i,false) := by
    unfold v
    rw [hbar,map_mul]
    exact C.odd u _
  have orbit (g : G) (e) : ρ g (v e) = v (τ g e) := by
    unfold v
    have he : σ (τ g e) = g * σ e := σ.apply_symm_apply _
    rw [he,map_mul]
    rfl
  exact B.gallist hy (C.monomial u) v hv odd τ orbit H normal refines

end Nilsson.FourSharp.Lattice.Data

#print axioms Nilsson.FourSharp.Lattice.Data.normal_closure
