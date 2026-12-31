module

public import Nilsson.RankResidual

/-! Equality of the stable-rank defects under removal of a summand
whose projector already belongs to the algebra. -/
@[expose] public section
noncomputable section
namespace Nilsson.CycleRank
open Module LinearMap

variable {F K V W : Type*} [Field F] [Field K] [CharZero K] [Algebra F K]
  [AddCommGroup V] [Module K V] [Module F V] [IsScalarTower F K V]
  [AddCommGroup W] [Module K W] [Module F W] [IsScalarTower F K W]
  [FiniteDimensional K V] [FiniteDimensional K W]
  {J : Actions F K V} {I : Actions F K W}

structure Compression (J : Actions F K V) (I : Actions F K W) where
  inc : V →ₗ[K] W
  pr : W →ₗ[K] V
  split : pr.comp inc = 1
  lower : 1 - inc.comp pr ∈ I
  restrict : ∀ x ∈ I, pr.comp (x.comp inc) ∈ J
  extend : ∀ x ∈ J, inc.comp (x.comp pr) ∈ I

namespace Compression
variable (C : Compression J I)

def lift (x : End K V) : End K W := C.inc.comp (x.comp C.pr)

omit [FiniteDimensional K V] [FiniteDimensional K W] [CharZero K] in
theorem lift_mul (x y : End K V) : C.lift (x*y) = C.lift x * C.lift y := by
  ext v
  have he := DFunLike.congr_fun C.split (y (C.pr v))
  simp only [comp_apply,one_apply_eq_self] at he
  simp only [lift,mul_apply_eq_comp,comp_apply,he]

omit [CharZero K] in
theorem trace_lift (x : End K V) : trace K W (C.lift x) = trace K V x := by
  rw [lift,trace_comp_comm',LinearMap.comp_assoc,C.split]
  rfl

include C in
omit [CharZero K] in
theorem traced (h : Traced I) : Traced J := by
  intro x hx
  rw [← C.trace_lift x]
  exact h _ (C.extend _ hx)

def complete (x : End K V) : End K W := 1 - C.lift (1-x)

omit [FiniteDimensional K V] [FiniteDimensional K W] [CharZero K] in
theorem mem {x : End K V} (hx : x ∈ J) : C.complete x ∈ I := by
  have he : C.complete x = (1 - C.inc.comp C.pr) + C.lift x := by
    ext v
    simp [complete,lift,sub_eq_add_neg,add_assoc]
    exact add_comm _ _
  rw [he]
  exact add_mem C.lower (C.extend _ hx)

omit [FiniteDimensional K V] [FiniteDimensional K W] [CharZero K] in
theorem idempotent {x : End K V} (hx : IsIdempotentElem x) :
    IsIdempotentElem (C.complete x) := by
  apply compl_idem
  rw [IsIdempotentElem,← C.lift_mul,(compl_idem hx).eq]

omit [CharZero K] in
theorem unit {x : End K V} (hx : TraceUnit J x) : TraceUnit I (C.complete x) := by
  intro y hy
  rw [complete,sub_sub_cancel,lift]
  change trace K W ((y.comp (C.inc.comp (1-x))).comp C.pr) = 0
  rw [trace_comp_comm']
  exact hx _ (C.restrict y hy)

include C in
/-- Equality of the two residual dimensions in Proposition constant. -/
theorem defect_eq (h : Traced I) : defect J = defect I := by
  have ht := C.traced h
  obtain ⟨p,hp,e,hu,_⟩ := idemp ht
  have hc := (C.unit hu).dim h (C.mem hp) (C.idempotent e)
  rw [← hu.dim ht hp e,← hc,complete,sub_sub_cancel]
  apply Nat.cast_injective (R := K)
  have he : IsIdempotentElem (C.lift (1-p)) := by
    rw [IsIdempotentElem,← C.lift_mul,(compl_idem e).eq]
  rw [← he.isProj_range.trace,← (compl_idem e).isProj_range.trace,C.trace_lift]

end Compression
end Nilsson.CycleRank
