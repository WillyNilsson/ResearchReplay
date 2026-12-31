module

public import Nilsson.RankStable
public import Mathlib.Order.Lattice.Nat

/-! The idempotent and defect of ranks.tex. The proof uses a maximal-rank
projector, avoiding any assumption on a semisimple quotient. -/
@[expose] public section
noncomputable section
namespace Nilsson.CycleRank
open Module LinearMap TracePowers

variable {F k V : Type*} [Field F] [Field k] [CharZero k] [Algebra F k]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  [Module F V] [IsScalarTower F k V]
  (J : Actions F k V)

structure Maximal (p : End k V) : Prop where
  mem : p ∈ J
  idem : IsIdempotentElem p
  greatest : ∀ a ∈ J, IsIdempotentElem a → finrank k (range a) ≤ finrank k (range p)

def TraceUnit (p : End k V) : Prop :=
  ∀ x ∈ J, trace k V (x * (1-p)) = 0

def defect := finrank k V - sSup {n | ∃ x ∈ J, stableRank x = n}

variable {J} {p q : End k V}

theorem Maximal.orthogonal (hp : Maximal J p) (hq : q ∈ J)
    (e : IsIdempotentElem q) (hl : p*q = 0) (hr : q*p = 0) : q = 0 := by
  have he : IsIdempotentElem (p+q) := by
    unfold IsIdempotentElem
    rw [add_mul,mul_add,mul_add,hl,hr,zero_add,add_zero,hp.idem.eq,e.eq]
  have h := hp.greatest _ (add_mem hp.mem hq) he
  have t := map_add (trace k V) p q
  rw [he.isProj_range.trace,hp.idem.isProj_range.trace,e.isProj_range.trace,← Nat.cast_add] at t
  have ht := Nat.cast_injective (R := k) t
  apply LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero e
  rw [e.isProj_range.trace,show finrank k (range q) = 0 by omega,Nat.cast_zero]

theorem Maximal.corner (hp : Maximal J p) (ht : Traced J)
    (x : End k V) (hx : x ∈ J) : IsNilpotent ((1-p)*x*(1-p)) := by
  have hy : (1-p)*x*(1-p) ∈ J := by
    have h : (1-p)*x ∈ J := by rw [sub_mul,one_mul]; exact sub_mem hx (mul_mem hp.mem hx)
    rw [mul_sub,mul_one]
    exact sub_mem h (mul_mem h hp.mem)
  obtain ⟨q,hq,e,_,⟨n,hn⟩,⟨a,ha,hb⟩⟩ := stable J ht _ hy
  have hq0 : q = 0 := by
    refine hp.orthogonal hq e ?_ ?_
    · rw [ha,← mul_assoc,← mul_assoc,← mul_assoc,mul_sub p,mul_one,hp.idem.eq,sub_self]
      simp
    rw [hb,mul_assoc,mul_assoc,sub_mul 1 p p,one_mul,hp.idem.eq,sub_self]
    simp
  rw [hq0,mul_zero] at hn
  exact ⟨n,hn.symm⟩

theorem Maximal.trace_unit (hp : Maximal J p) (ht : Traced J) : TraceUnit J p := by
  intro x hx
  have hz := (isNilpotent_trace_of_isNilpotent (hp.corner ht x hx)).eq_zero
  have h : (1-p)*(1-p) = 1-p := by
    rw [sub_mul,one_mul,mul_sub,mul_one,hp.idem.eq,sub_self,sub_zero]
  rwa [mul_assoc,trace_mul_comm, mul_assoc,h] at hz

theorem Maximal.upper (hp : Maximal J p) (ht : Traced J) (x : End k V)
    (hx : x ∈ J) : stableRank x ≤ finrank k (range p) := by
  obtain ⟨q,hq,e,h,_⟩ := stable J ht x hx
  exact h.trans (hp.greatest q hq e)

omit [CharZero k] in
theorem idem_stable (hp : IsIdempotentElem p) : stableRank p = finrank k (range p) := by
  unfold stableRank
  rcases Nat.eq_zero_or_pos (finrank k V) with h | h
  · have a := (range p).finrank_le
    have b := (range (p ^ finrank k V)).finrank_le
    omega
  obtain ⟨d,hd⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  rw [hd,hp.pow_succ_eq]

theorem Maximal.rank (hp : Maximal J p) (ht : Traced J) :
    finrank k (range p) = finrank k V - defect J := by
  let S := {n | ∃ x ∈ J, stableRank x = n}
  have h1 : finrank k (range p) ∈ S := ⟨p,hp.mem,idem_stable hp.idem⟩
  have hb : ∀ n ∈ S, n ≤ finrank k (range p) := by
    rintro n ⟨x,hx,rfl⟩
    exact hp.upper ht _ hx
  have hs : sSup S = finrank k (range p) :=
    le_antisymm (csSup_le ⟨_,h1⟩ hb) (le_csSup ⟨_,hb⟩ h1)
  change finrank k (range p) = finrank k V - (finrank k V - sSup S)
  rw [hs,Nat.sub_sub_self (Submodule.finrank_le _)]

theorem idemp (ht : Traced J) : ∃ p ∈ J, IsIdempotentElem p ∧ TraceUnit J p ∧
    finrank k (range p) = finrank k V - defect J := by
  obtain ⟨p,hp,e,hm⟩ := max_projector J
  have h : Maximal J p := ⟨hp,e,hm⟩
  exact ⟨p,hp,e,h.trace_unit ht,h.rank ht⟩

end Nilsson.CycleRank
