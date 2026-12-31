module

public import Nilsson.RankIdempotent
public import Nilsson.RankAdjoint
import Mathlib.Tactic.NoncommRing

/-! Lift a trace identity to a self-adjoint idempotent and identify its
residual dimension, still over the original algebra of correspondences. -/
@[expose] public section
noncomputable section
namespace Nilsson.CycleRank
open Module LinearMap TracePowers

variable {F k V : Type*} [Field F] [Field k] [CharZero k] [Algebra F k]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  [Module F V] [IsScalarTower F k V]
  {J : Actions F k V} {p q : End k V}

omit [FiniteDimensional k V] [CharZero k] in
theorem TraceUnit.eq (h : TraceUnit J p) {x : End k V} (hx : x ∈ J) :
    trace k V (x * p) = trace k V x := by
  have he := h x hx
  rwa [mul_sub,mul_one,map_sub,sub_eq_zero,eq_comm] at he

omit [FiniteDimensional k V] [CharZero k] in
theorem unit_of_eq (h : ∀ x ∈ J, trace k V (x * p) = trace k V x) :
    TraceUnit J p := by
  intro x hx
  rw [mul_sub,mul_one,map_sub,h x hx,sub_self]

theorem TraceUnit.rank_eq (hp : TraceUnit J p) (hq : TraceUnit J q) (mp : p ∈ J)
    (mq : q ∈ J) (ep : IsIdempotentElem p) (eq : IsIdempotentElem q) :
    finrank k (range p) = finrank k (range q) := by
  have ht := (hq.eq mp).symm.trans ((trace_mul_comm _ p q).trans (hp.eq mq))
  rw [ep.isProj_range.trace,eq.isProj_range.trace] at ht
  exact Nat.cast_injective (R := k) ht

theorem TraceUnit.error (hp : TraceUnit J p) (mp : p ∈ J) :
    IsNilpotent (p*p-p) := by
  apply nilpotent
  intro i
  cases i with
  | zero => rw [pow_one,map_sub,hp.eq mp,sub_self]
  | succ i =>
    have hm : (p*p-p)^(i+1) ∈ J := by
      induction i with
      | zero => rw [pow_one]; exact sub_mem (mul_mem mp mp) mp
      | succ i ih => rw [pow_succ]; exact mul_mem ih (sub_mem (mul_mem mp mp) mp)
    rw [pow_succ,mul_sub,← mul_assoc,map_sub,hp.eq (mul_mem hm mp),sub_self]

omit [FiniteDimensional k V] [CharZero k] in
theorem TraceUnit.step (hp : TraceUnit J p) (mp : p ∈ J) :
    Projector.step p ∈ J ∧ TraceUnit J (Projector.step p) := by
  have h2 := mul_mem mp mp
  have h3 := mul_mem h2 mp
  have he : Projector.step p = p*p + p*p + p*p - (p*p*p + p*p*p) := by
    unfold Projector.step
    noncomm_ring
  rw [he]
  refine ⟨sub_mem (add_mem (add_mem h2 h2) h2) (add_mem h3 h3),unit_of_eq ?_⟩
  intro x hx
  have e2 : trace k V (x * (p*p)) = trace k V x := by
    rw [← mul_assoc,hp.eq (mul_mem hx mp),hp.eq hx]
  have e3 : trace k V (x * (p*p*p)) = trace k V x := by
    rw [← mul_assoc,hp.eq (mul_mem hx h2),e2]
  simp only [mul_add,mul_sub,map_add,map_sub,e2,e3]
  abel

omit [FiniteDimensional k V] [CharZero k] in
theorem TraceUnit.correct (hp : TraceUnit J p) (mp : p ∈ J) (n : ℕ) :
    Projector.correct p n ∈ J ∧ TraceUnit J (Projector.correct p n) :=
  Projector.preserve (fun x => x ∈ J ∧ TraceUnit J x) (fun _ h => h.2.step h.1)
    p ⟨mp,hp⟩ n

variable (P : Pairing k V)

def StableAdjoint (P : Pairing k V) (J : Actions F k V) : Prop :=
  ∀ x ∈ J, P.adj x ∈ J

omit [CharZero k] in
theorem TraceUnit.adjoint (hp : TraceUnit J p) (h : StableAdjoint P J) :
    TraceUnit J (P.adj p) := by
  apply unit_of_eq
  intro x hx
  rw [← P.trace_adj (x * P.adj p),P.adj_mul,P.adj_adj,trace_mul_comm,
    hp.eq (h x hx),P.trace_adj]

theorem symmetrize [CharZero F] (h : StableAdjoint P J) (mp : p ∈ J)
    (hp : TraceUnit J p) : ∃ a ∈ J, P.adj a = a ∧ TraceUnit J a := by
  let a := (2:F)⁻¹ • (p + P.adj p)
  have he : a+a = p + P.adj p := by
    unfold a
    rw [← add_smul,← two_mul,mul_inv_cancel₀ (two_ne_zero (α := F)),one_smul]
  have double : ∀ x y : k, x+x = y+y → x = y := by
    intro x y heq
    rw [← two_mul,← two_mul] at heq
    exact mul_left_cancel₀ two_ne_zero heq
  refine ⟨a,SMulMemClass.smul_mem _ (add_mem mp (h _ mp)),?_,unit_of_eq ?_⟩
  · have hs : P.adj a + P.adj a = a+a := by
      rw [← map_add,he,map_add,P.adj_adj,add_comm]
    apply P.ext_end
    intro x y
    apply double
    exact (by simpa using congrArg (fun z : End k V => P.B (z x) y) hs)
  intro x hx
  apply double
  rw [← map_add,← mul_add,he,mul_add,map_add,hp.eq hx,(hp.adjoint P h).eq hx]

end Nilsson.CycleRank
