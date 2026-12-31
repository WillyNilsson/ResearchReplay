module

public import Nilsson.KugaAd

/-! Division of two lifts of the same orthogonal transformation.
Right linearity and parity give the even part of the centralizer. -/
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

structure Compatible : Prop where
  right : ∀ a b, u (a * b) = u a * b
  parity : ∀ a, u (involute a) = involute (u a)
  polar : ∀ a b, P (u a) (u b) = P a b

omit [CharZero K] [FiniteDimensional K T] in
theorem Compatible.by_unit (hu : Compatible Q u P) :
    ∃ a : Cˣ, ∀ b : C, u b = a.val * b := by
  have h : ∀ x, u x = u 1 * x := by
    intro x
    simpa only [one_mul] using hu.right 1 x
  have hx : u 1 * u.symm 1 = 1 := (h _).symm.trans (u.apply_symm_apply _)
  have hy : u.symm 1 * u 1 = 1 := by
    apply u.injective
    rw [hu.right,u.apply_symm_apply,one_mul]
  exact ⟨⟨u 1,u.symm 1,hx,hy⟩,h⟩

omit [CharZero K] [FiniteDimensional K T] in
theorem Compatible.quotient (hu : Compatible Q u P) (hv : Compatible Q v P) :
    Compatible Q (u.trans v.symm) P where
  right a b := by
    apply v.injective
    simp only [LinearEquiv.trans_apply,hv.right,LinearEquiv.apply_symm_apply,hu.right]
  parity a := by
    apply v.injective
    simp only [LinearEquiv.trans_apply,hv.parity,LinearEquiv.apply_symm_apply,hu.parity]
  polar a b := by
    rw [← hv.polar]
    simp only [LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply,hu.polar]

omit [CharZero K] [FiniteDimensional K T] in
theorem Action.intertwine {g : T ≃ₗ[K] T} (h : Action Q u g) (t : T) (x : C) :
    u (ι Q t * x) = ι Q (g t) * u x := by
  have e := LinearMap.congr_fun (h t) (u x)
  simp only [LinearEquiv.conj_apply_apply,
    LinearEquiv.symm_apply_apply,left_apply] at e
  exact e

omit [CharZero K] [FiniteDimensional K T] in
theorem Action.quotient {g : T ≃ₗ[K] T} (hu : Action Q u g) (hv : Action Q v g)
    (t : T) (x : C) :
    (u.trans v.symm) (ι Q t * x) = ι Q t * (u.trans v.symm) x := by
  apply v.injective
  simp only [LinearEquiv.trans_apply,Action.intertwine Q v hv,LinearEquiv.apply_symm_apply,
    Action.intertwine Q u hu]

include hn in
theorem centralizer (hu : Compatible Q u P)
    (hc : ∀ t x, u (ι Q t * x) = ι Q t * u x) :
    ∃ c : K, ∀ x, u x = c • x := by
  have he : involute (u 1) = u 1 := by rw [← hu.parity,map_one]
  have hs : ∀ t, u 1 * ι Q t = ι Q t * u 1 := by
    intro t
    rw [← hu.right,one_mul,← hc,mul_one]
  obtain ⟨c,hc⟩ := even_center Q hn he hs
  refine ⟨c,fun x => ?_⟩
  rw [Algebra.smul_def,hc,← hu.right,one_mul]

end Nilsson.Kuga
