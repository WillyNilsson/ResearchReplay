module

public import Nilsson.KugaSkew

/-! A CM pair is represented by two disjoint idempotents adjoint
under the quadratic pairing. Their difference recovers the factors. -/
@[expose] public section
noncomputable section
namespace Nilsson.Kuga
open CliffordAlgebra Module LinearMap

variable {K T : Type*} [Field K] [CharZero K] [AddCommGroup T] [Module K T]
    [FiniteDimensional K T] (Q : QuadraticForm K T) (hn : Regular Q)

local notation "C" => CliffordAlgebra Q
variable (p q : End K T) (g : T ≃ₗ[K] T)

structure Paired : Prop where
  pp : ∀ t, p (p t) = p t
  qq : ∀ t, q (q t) = q t
  pq : ∀ t, p (q t) = 0
  qp : ∀ t, q (p t) = 0
  adj : ∀ x y, Q.polarBilin (p x) y = Q.polarBilin x (q y)

def Stable : Prop := ∀ t, p t = t → p (g t) = g t

omit [CharZero K] [FiniteDimensional K T] in
theorem Paired.flip (e : Paired Q p q) : Paired Q q p where
  pp := e.qq
  qq := e.pp
  pq := e.qp
  qp := e.pq
  adj x y := by rw [polar_swap,← e.adj y x,polar_swap Q (p y)]

omit [CharZero K] [FiniteDimensional K T] in
theorem Paired.skew (e : Paired Q p q) : Skew Q (p - q) := by
  intro x y
  rw [LinearMap.sub_apply,LinearMap.sub_apply,map_sub,LinearMap.sub_apply,map_sub,
    e.adj,(Paired.flip Q p q e).adj,neg_sub]

omit [FiniteDimensional K T] in
theorem Paired.recognize (e : Paired Q p q) (x : T) : (p - q) x = x ↔ p x = x := by
  rw [LinearMap.sub_apply]
  constructor
  · intro h
    have hh := congrArg q h
    rw [map_sub,e.qp,e.qq,zero_sub] at hh
    have hq : q x = 0 := by
      have h₂ : (2 : K) • q x = 0 := by rw [two_smul,← neg_eq_iff_add_eq_zero,hh]
      exact (smul_eq_zero.mp h₂).resolve_left two_ne_zero
    rwa [hq,sub_zero] at h
  · intro h
    have hq := e.qp x
    rw [h] at hq
    rw [h,hq,sub_zero]

omit [FiniteDimensional K T] in
theorem Paired.stable (e : Paired Q p q) (hc : ∀ x, g ((p - q) x) = (p - q) (g x)) :
    Stable p g ∧ Stable q g := by
  constructor
  · intro x hx
    apply (Paired.recognize Q p q e _).mp
    rw [← hc,(Paired.recognize Q p q e _).mpr hx]
  · intro x hx
    have hf := Paired.flip Q p q e
    have h := (Paired.recognize Q q p hf _).mpr hx
    apply (Paired.recognize Q q p hf _).mp
    rw [← neg_sub p q,LinearMap.neg_apply,← hc,← map_neg,← LinearMap.neg_apply,neg_sub,h]

end Nilsson.Kuga
