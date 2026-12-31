module

public import Nilsson.RealChern

/-!
# The middle lift W of real.tex

The pairings are bilinear, with no symmetry assumption. Products of
two odd classes are evaluated by these pairings. Multiplication in T
describes the action of even operators, including on odd vectors.
-/

@[expose] public section
noncomputable section
namespace Nilsson.RealBounds

open Finset
open LinearMap (BilinForm)

variable {K T : Type*} [Field K] [CharZero K] [CommRing T] [Algebra K T]
    {a α : ℚ} {d l : ℕ} {y : K}

/-- Projective bundle input for T over B × ℙˡ. The subspace `base`
represents pulled-back classes from the latter. Only the leading power
of ξ survives proper pushforward. -/
structure Projective (P : Twist T a α d l y) where
  ξ : T
  relation : ∑ j ∈ range (d+l+2), ξ^(d+l+1-j) * ((-1:T)^j * P.c j) = 0
  base : Submodule K T
  u_base : P.u ∈ base
  stable : ∀ j ≤ d+l, ∀ b ∈ base, P.c j * b ∈ base
  push : T →ₗ[K] T
  coefficient : ∀ j ≤ d+l, ∀ b ∈ base,
    push (ξ^(d+l-j) * b) = if j=0 then b else 0
  pairT : BilinForm K T
  pairBase : BilinForm K T
  balance : ∀ b c, pairT (ξ*b) c = pairT b (ξ*c)
  adjoint : ∀ b ∈ base, ∀ c, pairT b c = pairBase b (push c)
  balance_base : ∀ j ≤ d+l, ∀ b ∈ base, ∀ c ∈ base,
    pairBase (P.c j*b) c = pairBase b (P.c j*c)

namespace Projective

variable {P : Twist T a α d l y} (Q : Projective P)

def W (f : T) : T := ∑ j ∈ range (d+l+1),
  Q.ξ^(d+l-j) * (((-1:T)^j * P.c j) * f)

omit [CharZero K] in
theorem signed_base (f : T) (hf : f ∈ Q.base) (j : ℕ) (hj : j ≤ d+l) :
    (-1:T)^j * P.c j * f ∈ Q.base := by
  rw [mul_assoc]
  rcases neg_one_pow_eq_or T j with he | he
  · rw [he, one_mul]
    exact Q.stable j hj f hf
  rw [he, neg_one_mul]
  exact Q.base.neg_mem (Q.stable j hj f hf)

omit [CharZero K] in
theorem recover (f : T) (hf : f ∈ Q.base) : Q.push (Q.W f) = f := by
  rw [W, map_sum, sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
  · rw [pow_zero, one_mul, P.unit, one_mul, Q.coefficient 0 (Nat.zero_le _) f hf,
      ite_eq_left rfl]
  intro j hj hj0
  have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [Q.coefficient j hj' _ (Q.signed_base f hf j hj'), ite_eq_right hj0]

omit [CharZero K] in
theorem detect : Q.W P.u ≠ 0 := by
  intro he
  exact P.nonzero ((Q.recover P.u Q.u_base).symm.trans ((congrArg Q.push he).trans (map_zero _)))

omit [CharZero K] in
theorem primitive : Q.ξ * Q.W P.u = 0 := by
  have he := congrArg (· * P.u) Q.relation
  rw [sum_range_succ, add_mul, sum_mul, Nat.sub_self, pow_zero, one_mul, mul_assoc,
    P.kill, mul_zero, add_zero, zero_mul] at he
  rw [← he, W, mul_sum]
  apply sum_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  rw [← mul_assoc, ← pow_succ', show d+l-j+1 = d+l+1-j by omega, ← mul_assoc]

omit [CharZero K] in
theorem constant_term (f : T) :
    Q.pairT (Q.W f) (Q.W P.u) =
      Q.pairT (((-1:T)^(d+l) * P.c (d+l)) * f) (Q.W P.u) := by
  rw [show Q.W f = ∑ j ∈ range (d+l+1),
    Q.ξ^(d+l-j) * (((-1:T)^j * P.c j) * f) from rfl]
  rw [map_sum, LinearMap.sum_apply, sum_eq_single_of_mem (d+l) (mem_range.mpr (by omega))]
  · rw [Nat.sub_self, pow_zero, one_mul]
  intro j hj hj'
  have hl := mem_range.mp hj
  rw [show d+l-j = d+l-j-1+1 by omega, pow_succ', mul_assoc Q.ξ, Q.balance, Q.primitive,
    map_zero]

/-- Equation W, before integrating the projective space ℙˡ. -/
theorem pair_W (f : T) (hf : f ∈ Q.base) :
    Q.pairT (Q.W f) (Q.W P.u) =
      (-1:K)^(d+l) * boundValue a α d l y *
        Q.pairBase f (P.z^l * (P.H^d * P.u)) := by
  rw [Q.constant_term, Q.adjoint _ (Q.signed_base f hf _ le_rfl),
    Q.recover _ Q.u_base, mul_assoc, show (-1:T)^(d+l) * (P.c (d+l) * f) =
      (-1:K)^(d+l) • (P.c (d+l) * f) by
        rw [Algebra.smul_def, map_pow, map_neg, map_one],
    map_smul, LinearMap.smul_apply, Q.balance_base _ le_rfl f hf P.u Q.u_base, P.action,
    ← Algebra.smul_def, map_smul, smul_eq_mul, smul_eq_mul, mul_assoc]

end Projective
end Nilsson.RealBounds

#print axioms Nilsson.RealBounds.Projective.primitive
#print axioms Nilsson.RealBounds.Projective.detect
#print axioms Nilsson.RealBounds.Projective.pair_W
