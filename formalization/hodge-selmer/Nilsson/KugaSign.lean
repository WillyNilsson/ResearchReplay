module

public import Nilsson.KugaComm

/-! The kernel of the action on the vector space, inside the polarized
even regular representation, consists only of the two signs. -/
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

omit [FiniteDimensional K T] [CharZero K] in
theorem scalar_sign (hp : P ≠ 0) (hu : Compatible Q u P)
    {c : K} (hs : ∀ x, u x = c • x) : c = 1 ∨ c = -1 := by
  obtain ⟨x,y,hxy⟩ : ∃ x y, P x y ≠ 0 := by
    by_contra! h
    exact hp (by ext x y; exact h x y)
  have he := hu.polar x y
  rw [hs,hs,map_smul,map_smul,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul] at he
  apply mul_self_eq_one_iff.mp
  apply mul_right_cancel₀ hxy
  rw [mul_assoc,one_mul]
  exact he

include hn in
theorem two_lifts (hp : P ≠ 0) (hu : Compatible Q u P) (hv : Compatible Q v P)
    {g : T ≃ₗ[K] T} (hgu : Action Q u g) (hgv : Action Q v g) :
    u = v ∨ u = LinearEquiv.neg K * v := by
  have hd := Compatible.quotient Q u v P hu hv
  obtain ⟨c,hc⟩ := centralizer Q hn _ P hd (Action.quotient Q u v hgu hgv)
  have he (x : C) : u x = c • v x := by
    have e := congrArg v (hc x)
    simpa only [LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply,map_smul] using e
  rcases scalar_sign Q _ P hp hd hc with rfl|rfl
  · left
    ext x
    rw [he,one_smul]
  · right
    ext x
    rw [he,neg_one_smul,mul_apply_eq_comp,LinearEquiv.neg_apply]

/- Passing from the orthogonal image of the Hodge group to the group
on the full regular representation. -/
include hn in
theorem lift_mem (H : Subgroup Aut) (hp : P ≠ 0) (hu : Compatible Q u P)
    (hneg : LinearEquiv.neg K ∈ H) {g : T ≃ₗ[K] T} (hgu : Action Q u g)
    (lift : ∃ v ∈ H, Compatible Q v P ∧ Action Q v g) : u ∈ H := by
  obtain ⟨v,hv,hpv,hgv⟩ := lift
  rcases two_lifts Q hn u v P hp hu hpv hgu hgv with e | e
  · exact e.symm ▸ hv
  · rw [e]
    exact H.mul_mem hneg hv

end Nilsson.Kuga
