module

public import Nilsson.TraceDescent
public import Mathlib.Algebra.Algebra.NonUnitalSubalgebra
public import Mathlib.Data.Nat.Find

/-! Stable image projectors in a nonunital algebra with rational traces.
We work with endomorphisms over k and a possibly smaller coefficient field F. -/
@[expose] public section
noncomputable section
namespace Nilsson.CycleRank
open Module LinearMap TracePowers

variable {F k V : Type*} [Field F] [Field k] [CharZero k] [Algebra F k]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  [Module F V] [IsScalarTower F k V]

/-- The subalgebra need not be finite-dimensional over F. -/
abbrev Actions (F k V : Type*) [Field F] [Field k] [Algebra F k] [AddCommGroup V]
    [Module k V] [Module F V] [IsScalarTower F k V] :=
  NonUnitalSubalgebra F (End k V)

variable (J : Actions F k V)

def Traced : Prop := ∀ a ∈ J, ∃ c : F, algebraMap F k c = trace k V a

omit [CharZero k] in
theorem Traced.powers (h : Traced J) {x : End k V} (hx : x ∈ J) : RationalPowers F x := by
  intro i
  cases i with
  | zero => exact ⟨finrank k V, by rw [map_natCast,pow_zero,trace_one]⟩
  | succ i =>
    apply h
    induction i with
    | zero => rwa [pow_one]
    | succ i ih => rw [pow_succ]; exact mul_mem ih hx

omit [CharZero k] [FiniteDimensional k V] in
theorem mul_mem_adjoin {x y : End k V} (hx : x ∈ J)
    (hy : y ∈ Algebra.adjoin F ({x} : Set (End k V))) : x*y ∈ J := by
  change y ∈ (Algebra.adjoin F ({x} : Set (End k V))).toSubmodule at hy
  rw [Algebra.adjoin_eq_span,← Submonoid.powers_eq_closure] at hy
  induction hy using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨i,rfl⟩ := (Submonoid.mem_powers_iff _ _).mp hz
    clear hz
    induction i with
    | zero => rwa [pow_zero,mul_one]
    | succ n ih => rw [pow_succ,← mul_assoc]; exact mul_mem ih hx
  | zero => simp
  | add z t _ _ a b => rw [mul_add]; exact add_mem a b
  | smul a z _ h => rw [mul_smul_comm]; exact SMulMemClass.smul_mem a h

def stableRank (x : End k V) := finrank k (range (x ^ finrank k V))

omit [CharZero k] in
theorem stable_le {x p : End k V} (n : ℕ) (e : x^n * p = x^n) :
    stableRank x ≤ finrank k (range p) := by
  have hh : ker p ≤ ker (x^n) := by
    intro v hv
    have := DFunLike.congr_fun e v
    rw [mul_apply_eq_comp,mem_ker.mp hv,map_zero] at this
    exact mem_ker.mpr this.symm
  have h := Submodule.finrank_mono (hh.trans (End.ker_pow_le_ker_pow_finrank x n))
  have a := (x ^ finrank k V).finrank_range_add_finrank_ker
  have b := p.finrank_range_add_finrank_ker
  unfold stableRank
  omega

open scoped IsMulCommutative in
theorem stable (h : Traced J) (x : End k V) (hx : x ∈ J) :
    ∃ p ∈ J, IsIdempotentElem p ∧ stableRank x ≤ finrank k (range p) ∧
      (∃ n : ℕ, x^n*p = x^n) ∧ (∃ a, p = x*a ∧ p = a*x) := by
  let A := Algebra.adjoin F ({x} : Set (End k V))
  let a : A := ⟨x,Algebra.self_mem_adjoin_singleton F x⟩
  let : Module.Finite F A := Algebra.finite_adjoin_simple_of_isIntegral
    (integral_of_rational_powers x (Traced.powers J h hx))
  let : IsArtinianRing A := isArtinian_of_tower F inferInstance
  obtain ⟨b,n,hb,hs⟩ := stable_projector a
  have he : x^n * (x*b.val) = x^n := congrArg Subtype.val hs
  exact ⟨x*b.val,mul_mem_adjoin J hx b.2,congrArg Subtype.val hb.eq,
    stable_le n he,⟨n,he⟩,⟨b.val,rfl,congrArg Subtype.val (mul_comm a b)⟩⟩

omit [CharZero k] in
theorem max_projector :
    ∃ p ∈ J, IsIdempotentElem p ∧
      ∀ a ∈ J, IsIdempotentElem a → finrank k (range a) ≤ finrank k (range p) := by
  classical
  let P (n : ℕ) := ∃ p ∈ J, IsIdempotentElem p ∧ finrank k (range p) = n
  have h0 : P 0 := ⟨0,zero_mem _,IsIdempotentElem.zero,by simp⟩
  obtain ⟨p,hp,e,eq⟩ := Nat.findGreatest_spec (P := P) (Nat.zero_le (finrank k V)) h0
  refine ⟨p,hp,e,fun a ha h => ?_⟩
  rw [eq]
  exact Nat.le_findGreatest (Submodule.finrank_le _) ⟨a,ha,h,rfl⟩

end Nilsson.CycleRank
