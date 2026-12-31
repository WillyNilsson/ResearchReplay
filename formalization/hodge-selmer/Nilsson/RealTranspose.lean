module

public import Nilsson.RealLift

/-!
# The pairing of the correspondence with W(u)

Compute F and the transpose coefficient on all test vectors before
passing to a graph cycle. This step uses the two projective pushforward
identities and no assumption on a graph or on the parity of the vector.
-/

@[expose] public section
noncomputable section
namespace Nilsson.RealBounds

open Finset Hodge.Auxiliary
open LinearMap (BilinForm)

variable {K T S : Type*} [Field K] [CharZero K] [CommRing T] [Algebra K T]
    [CommRing S] [Algebra K S] {a α : ℚ} {d l : ℕ} {y : K} {P : Twist T a α d l y}

/-- Pullback and proper pushforward for the product S with 2s lines.
The original classes in B form `origin` inside the projective base.
On those classes, pairing after multiplication by z^l computes the
original pairing on B. -/
structure Lines (S : Type*) [CommRing S] [Algebra K S] (Q : Projective P) where
  origin : Submodule K T
  origin_base : origin ≤ Q.base
  original : P.u ∈ origin
  stable : ∀ b ∈ origin, P.H*b ∈ origin
  lines : Proper.Lines S (Fin (d+l))
  pull : T →ₗ[K] S
  push : S →ₗ[K] T
  push_mem : ∀ g, push g ∈ origin
  integrate : ∀ b ∈ origin, push (pull b * pt lines) = b
  hB : S
  pull_H : ∀ b ∈ origin, pull (P.H*b) = hB * pull b
  pairS : BilinForm K S
  adjoint : ∀ g, ∀ b ∈ origin, Q.pairBase (push g) (P.z^l*b) = pairS g (pull b)
  balance : ∀ g b, pairS (g * x₀ lines) b = pairS g (b * x₀ lines)

namespace Lines

variable {Q : Projective P} (M : Lines S Q)

def h : S := M.hB + M.lines.polarization

def w : S := x₀ M.lines

def v : S := M.pull P.u * M.w

def normalize (f : S) : T := ((-2:K)^(d+l))⁻¹ • M.push (f * M.w)

def F (f : S) : T := Q.W (M.normalize f)

omit [CharZero K] in
theorem origin_power (m : ℕ) : P.H^m * P.u ∈ M.origin := by
  induction m with
  | zero => rw [pow_zero, one_mul]; exact M.original
  | succ m ih => rw [pow_succ', mul_assoc]; exact M.stable _ ih

omit [CharZero K] in
theorem lift_power (m : ℕ) : M.h^m * M.v = M.pull (P.H^m * P.u) * M.w := by
  induction m with
  | zero => rw [pow_zero, one_mul, pow_zero, one_mul]; rfl
  | succ m ih =>
    rw [pow_succ', mul_assoc, ih, pow_succ' P.H, mul_assoc P.H, M.pull_H _ (M.origin_power m)]
    rw [h, add_mul, mul_left_comm M.lines.polarization, w, Hodge.Auxiliary.primitive, mul_zero,
      add_zero, mul_assoc]

omit [CharZero K] in
theorem primitive : M.h^(d+1) * M.v = 0 := by
  rw [M.lift_power, P.primitive, map_zero, zero_mul]

theorem normalized_v : M.normalize M.v = P.u := by
  have hn : (-2:K)^(d+l) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr two_ne_zero)
  rw [normalize, v, mul_assoc, ← sq, w, square,
    show M.pull P.u * ((-2:S)^(d+l) * pt M.lines) =
      (-2:K)^(d+l) • (M.pull P.u * pt M.lines) by
        rw [Algebra.smul_def, map_pow, map_neg, map_ofNat]; ring,
    map_smul, M.integrate _ M.original, inv_smul_smul₀ hn]

theorem F_v : M.F M.v = Q.W P.u := by rw [F, M.normalized_v]

omit [CharZero K] in
theorem normalize_base (f : S) : M.normalize f ∈ Q.base :=
  M.origin_base (M.origin.smul_mem _ (M.push_mem _))

/-- The factor 2^(−s) is obtained from the two signed powers, for
either sign of α and including vanishing of the tested value. -/
theorem transpose_pair (f : S) :
    Q.pairT (M.F f) (Q.W P.u) =
      M.pairS f ((boundValue a α d l y / (2:K)^(d+l)) • (M.h^d * M.v)) := by
  rw [F, Q.pair_W _ (M.normalize_base f), normalize, map_smul, LinearMap.smul_apply,
    M.adjoint _ _ (M.origin_power d), w, M.balance, M.lift_power, w,
    map_smul, smul_eq_mul, smul_eq_mul, neg_pow (2:K), mul_inv]
  rw [show (-1:K)^(d+l) * boundValue a α d l y *
      (((-1:K)^(d+l))⁻¹ * ((2:K)^(d+l))⁻¹ * M.pairS f (M.pull (P.H^d * P.u) * x₀ M.lines)) =
      ((-1:K)^(d+l) * ((-1:K)^(d+l))⁻¹) * (boundValue a α d l y / (2:K)^(d+l)) *
        M.pairS f (M.pull (P.H^d * P.u) * x₀ M.lines) by rw [div_eq_mul_inv]; ring,
    mul_inv_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)), one_mul]

end Lines
end Nilsson.RealBounds

#print axioms Nilsson.RealBounds.Lines.F_v
#print axioms Nilsson.RealBounds.Lines.transpose_pair
