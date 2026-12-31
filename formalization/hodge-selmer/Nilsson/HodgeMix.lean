module

public import Nilsson.HodgeMiddle

/-!
# The projective perturbation in Proposition `mix`

Use signed Chern classes c_j = (−1)^j c_j(F) of F = E ⊕ O(tL).
A finite cover is absorbed into the pullback and the degree in the
integration formula. These same calculations work in cohomology and
in the numerical quotient whenever the projective identities hold there.
-/

@[expose] public section
noncomputable section
namespace Nilsson.Hodge.Mixed

open Finset Filter Topology

variable {R : Type*} [CommRing R] [Algebra ℚ R]
    {tr : R →+ ℚ} {L Ω Θ x : R} {t : ℚ} {s : ℕ}

/-- The projective bundle and cover for a single positive rational twist.
Ω denotes the top Chern class of E and Θ denotes L c_(s−1)(E).
The trace is the rational degree on algebraic classes. -/
structure Bundle (tr : R →+ ℚ) (L Ω Θ x : R) (t : ℚ) (s : ℕ) where
  S : Type*
  [comm : CommRing S]
  pull : R →+* S
  u : S
  c : ℕ → R
  unit : c 0 = 1
  next : c s = ((-1:ℚ)^s) • (Ω + t • Θ)
  top : c (s+1) = ((-1:ℚ)^(s+1) * t) • (L*Ω)
  relation : ∑ j ∈ range (s+2), u^(s+1-j) * pull (c j) = 0
  middle : AddSubgroup S
  graded : ∀ j ≤ s, u^(s-j) * pull (c j * x) ∈ middle
  degree : ℚ
  pos : 0 < degree
  integral : S →+ ℚ
  coefficient : ∀ j ≤ s, ∀ b : R,
    integral (u^(s-j) * pull b) = if j=0 then degree * tr b else 0

attribute [local instance] Bundle.comm

namespace Bundle

variable (B : Bundle tr L Ω Θ x t s)

def z : B.S := ∑ j ∈ range (s+1), B.u^(s-j) * B.pull (B.c j * x)

theorem graded_z : B.z ∈ B.middle :=
  B.middle.sum_mem fun j hj => B.graded j (Nat.le_of_lt_succ (mem_range.mp hj))

theorem primitive (h : L*Ω*x = 0) : B.u * B.z = 0 := by
  have he := congrArg (· * B.pull x) B.relation
  have hz : B.pull (B.c (s+1)) * B.pull x = 0 := by
    rw [← map_mul, B.top, smul_mul_assoc, h, smul_zero, map_zero]
  rw [sum_range_succ, add_mul, sum_mul, Nat.sub_self, pow_zero, one_mul, hz,
    add_zero, zero_mul] at he
  rw [← he, z, mul_sum]
  apply sum_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  rw [← mul_assoc, ← pow_succ', show s-j+1 = s+1-j by omega, map_mul, mul_assoc]

theorem integrate (b : R) : B.integral (B.z * B.pull b) = B.degree * tr (x*b) := by
  rw [z, sum_mul, map_sum, sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
  · rw [mul_assoc, ← map_mul, B.unit, one_mul, B.coefficient 0 (Nat.zero_le _), ite_eq_left rfl]
  intro j hj hj0
  rw [mul_assoc, ← map_mul, B.coefficient j (Nat.le_of_lt_succ (mem_range.mp hj)),
    ite_eq_right hj0]

theorem square (h : L*Ω*x = 0) : B.z * B.z = B.z * B.pull (B.c s * x) := by
  have he : B.z * (∑ j ∈ range (s+1), B.u^(s-j) * B.pull (B.c j * x)) =
      B.z * B.pull (B.c s * x) := by
    rw [mul_sum, sum_eq_single_of_mem s (mem_range.mpr (by omega))]
    · rw [Nat.sub_self, pow_zero, one_mul]
    intro j hj hjs
    have hj' := mem_range.mp hj
    have hz := pow_mul_eq_zero_of_le (show 1 ≤ s-j by omega)
      (show B.u^1 * B.z = 0 by rw [pow_one, B.primitive h])
    rw [← mul_assoc, mul_comm B.z, hz, zero_mul]
  exact he

/-- The projective middle square gives the original mixed form plus
the perturbation, with the exact degree and sign. -/
theorem signed_square (i : ℕ) (h : L*Ω*x = 0) :
    (-1:ℚ)^(i+s) * B.integral (B.z * B.z) =
      B.degree * ((-1:ℚ)^i * (tr (x*(Ω*x)) + t * tr (x*(Θ*x)))) := by
  have hn : (-1:ℚ)^s * (-1:ℚ)^s = 1 := by rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
  rw [B.square h, B.integrate, B.next, smul_mul_assoc, mul_smul_comm, map_rat_smul,
    add_mul, mul_add, smul_mul_assoc, mul_smul_comm t, map_add, map_rat_smul, smul_eq_mul,
    smul_eq_mul, pow_add]
  conv_rhs =>
    lhs
    rw [← one_mul B.degree]
    lhs
    rw [← hn]
  ring

def MiddleSign (i : ℕ) : Prop :=
  ∀ y ∈ B.middle, B.u*y = 0 → 0 ≤ (-1:ℚ)^(i+s) * B.integral (y*y)

theorem perturbed (i : ℕ) (hm : B.MiddleSign i) (h : L*Ω*x = 0) :
    0 ≤ (-1:ℚ)^i * (tr (x*(Ω*x)) + t * tr (x*(Θ*x))) := by
  have hs := hm B.z B.graded_z (B.primitive h)
  rw [B.signed_square i h] at hs
  exact nonneg_of_mul_nonneg_right hs B.pos

end Bundle

/-- Arbitrarily small positive rational twists of denominator prime to
p suffice. In characteristic zero take p = 1. -/
theorem perturbation_limit (p : ℕ) (hp : 0 < p) (a b : ℚ)
    (h : ∀ q : ℕ, 0 < q → Nat.Coprime p q → 0 ≤ a + (q:ℚ)⁻¹*b) : 0 ≤ a := by
  by_contra! hneg
  have ho : ∀ᶠ t : ℚ in 𝓝 0, a + t*b < 0 :=
    (continuous_const.add (continuous_id.mul continuous_const)).continuousAt.eventually
      (gt_mem_nhds (show a + (0:ℚ)*b < 0 by simpa using hneg))
  obtain ⟨n,hn⟩ := Cyclic.nearby p hp _ ho
  have hcop : Nat.Coprime p (p*n+1) := by
    rw [Nat.coprime_mul_left_add_right]
    exact Nat.coprime_one_right _
  have hs := h (p*n+1) (by omega) hcop
  rw [Nat.cast_add, Nat.cast_one, Nat.cast_mul] at hs
  exact (not_lt.mpr hs) hn

/-- Semidefiniteness in Proposition `mix`. The middle signs are supplied
by Theorem `main` on the covers or by Proposition `span` on their
numerical spaces. -/
theorem nonnegative (tr : R →+ ℚ) (L Ω Θ x : R) (i s p : ℕ) (hp : 0 < p)
    (h : L*Ω*x = 0)
    (covers : ∀ q : ℕ, 0 < q → Nat.Coprime p q →
      ∃ B : Bundle tr L Ω Θ x (q:ℚ)⁻¹ s, B.MiddleSign i) :
    0 ≤ (-1:ℚ)^i * tr (x*(Ω*x)) := by
  apply perturbation_limit p hp _ ((-1:ℚ)^i * tr (x*(Θ*x)))
  intro q hq hcop
  obtain ⟨B,hB⟩ := covers q hq hcop
  convert B.perturbed i hB h using 1
  ring

end Nilsson.Hodge.Mixed

#print axioms Nilsson.Hodge.Mixed.Bundle.signed_square
#print axioms Nilsson.Hodge.Mixed.nonnegative
