module

public import Nilsson.RankTraceUnit

/-! The self-adjoint residual space in Lemma bad and the vanishing criterion
for the defect (s) of ranks.tex. -/
@[expose] public section
noncomputable section
namespace Nilsson.CycleRank
open Module LinearMap TracePowers

variable {F k V : Type*} [Field F] [Field k] [CharZero k] [Algebra F k]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  [Module F V] [IsScalarTower F k V]
  {J : Actions F k V} {p q : End k V}


omit [FiniteDimensional k V] [CharZero k] in
theorem compl_idem (e : IsIdempotentElem p) : IsIdempotentElem (1-p) := by
  unfold IsIdempotentElem
  rw [sub_mul,one_mul,mul_sub,mul_one,e.eq,sub_self,sub_zero]

theorem rank_compl (e : IsIdempotentElem p) :
    finrank k (range (1-p)) + finrank k (range p) = finrank k V := by
  have he := map_add (trace k V) (1-p) p
  rw [sub_add_cancel,trace_one,(compl_idem e).isProj_range.trace,
    e.isProj_range.trace,← Nat.cast_add] at he
  exact Nat.cast_injective (R := k) he.symm

theorem TraceUnit.dim (ht : Traced J) (hp : TraceUnit J p) (mp : p ∈ J)
    (ep : IsIdempotentElem p) : finrank k (range (1-p)) = defect J := by
  obtain ⟨q,mq,eq,hq,r⟩ := idemp ht
  have he := hp.rank_eq hq mp mq ep eq
  have hc := rank_compl ep
  have hd : defect J ≤ finrank k V := Nat.sub_le _ _
  omega

theorem zero_iff (ht : Traced J) : defect J = 0 ↔ (1 : End k V) ∈ J := by
  constructor
  · intro hd
    obtain ⟨p,mp,ep,hp,_⟩ := idemp ht
    have hz : (1-p) = 0 := by
      apply LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero (compl_idem ep)
      rw [(compl_idem ep).isProj_range.trace,hp.dim ht mp ep,hd,Nat.cast_zero]
    rwa [sub_eq_zero.mp hz]
  intro hm
  have h : TraceUnit J 1 := by intro x _; simp
  rw [← h.dim ht hm IsIdempotentElem.one]
  simp

/-- All conclusions about the missing summand before the Künneth calculation. -/
structure Residual (P : Pairing k V) (J : Actions F k V) (p : End k V) : Prop where
  mem : p ∈ J
  idem : IsIdempotentElem p
  adj : P.adj p = p
  test : TraceUnit J p
  dim : finrank k (range (1-p)) = defect J
  separates : ∀ x ∈ range (1-p), (∀ y ∈ range (1-p), P.B x y = 0) → x = 0

theorem residual [CharZero F] (P : Pairing k V) (ht : Traced J) (h : StableAdjoint P J) :
    ∃ p, Residual P J p := by
  obtain ⟨p,mp,_,hp,_⟩ := idemp ht
  obtain ⟨a,ma,sa,ha⟩ := symmetrize P h mp hp
  obtain ⟨n,hn⟩ := ha.error ma
  have e := Projector.idempotent a n hn
  obtain ⟨m,t⟩ := ha.correct ma n
  have hs := P.adj_correct a sa n
  refine ⟨_,m,e,hs,t,t.dim ht m e,?_⟩
  apply P.separates _ (compl_idem e)
  rw [map_sub,P.adj_one,hs]

theorem obstruction [CharZero F] (P : Pairing k V) (ht : Traced J)
    (h : StableAdjoint P J) (hn : (1 : End k V) ∉ J) :
    ∃ p, Residual P J p ∧ 0 < finrank k (range (1-p)) := by
  obtain ⟨p,hp⟩ := residual P ht h
  refine ⟨p,hp,?_⟩
  rw [hp.dim]
  exact Nat.pos_of_ne_zero (mt (zero_iff ht).mp hn)

end Nilsson.CycleRank
