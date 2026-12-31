module

public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Rat.Cast.CharZero
public import Mathlib.Tactic.Ring

/-!
# Detecting numerical triviality by alternating products

Algebraic argument of `signs.tex`, Lemma `wedge` and the completion of Theorem `main`.
All rings model even cohomology. The two maps to the square play the roles of the
two pullbacks. No injectivity of the exterior product is needed. We use the low
alternating class itself, whose Lefschetz image is a positive integral multiple
of the high alternating class. Thus the rational sign input applies without
dividing by a binomial coefficient in cohomology.
-/

@[expose] public section
namespace Nilsson.Hodge

open Finset

variable {R S T K : Type*} [CommRing R] [CommRing S] [CommRing T] [Field K]

/-- At the sum of the two string lengths only one binomial term survives. -/
theorem power_top (a b x : S) (m n : ℕ)
    (ha : a ^ (m+1) * x = 0) (hb : b ^ (n+1) * x = 0) :
    (a+b) ^ (m+n) * x = (m+n).choose m • (a^m * b^n * x) := by
  rw [add_pow, sum_mul, sum_eq_single_of_mem m (mem_range.mpr (by omega))]
  · rw [Nat.add_sub_cancel_left, nsmul_eq_mul]
    ring
  intro i _ hi
  rcases lt_or_gt_of_ne hi with h | h
  · have hzero := pow_mul_eq_zero_of_le (show n+1 ≤ m+n-i by omega) hb
    convert congrArg (fun y => a^i * ((m+n).choose i : S) * y) hzero using 1 <;> ring
  · have hzero := pow_mul_eq_zero_of_le (show m+1 ≤ i by omega) ha
    convert congrArg (fun y => b^(m+n-i) * ((m+n).choose i : S) * y) hzero using 1 <;> ring

/-- One step further the power vanishes. -/
theorem power_beyond (a b x : S) (m n : ℕ)
    (ha : a ^ (m+1) * x = 0) (hb : b ^ (n+1) * x = 0) :
    (a+b) ^ (m+n+1) * x = 0 := by
  rw [pow_succ', mul_assoc, power_top a b x m n ha hb, mul_smul_comm]
  have h : (a+b) * (a^m * b^n * x) = 0 := by
    calc
      _ = b^n * (a^(m+1) * x) + a^m * (b^(n+1) * x) := by ring
      _ = 0 := by rw [ha, hb, mul_zero, mul_zero, add_zero]
  rw [h, smul_zero]

/-- Abstract data of a self-product. The subrings record rational algebraic
classes. The low pieces are at the given even degree and twice that degree. -/
structure Square (S T K : Type*) [CommRing S] [CommRing T] [Field K] where
  left : S →+* T
  right : S →+* T
  tr : S →+ K
  tr₂ : T →+ K
  product : ∀ a b, tr₂ (left a * right b) = tr a * tr b
  low : Set S
  low₂ : AddSubgroup T
  graded : ∀ a ∈ low, ∀ b ∈ low, left a * right b ∈ low₂
  alg : Subring S
  alg₂ : Subring T
  exterior : ∀ a ∈ alg, ∀ b ∈ alg, left a * right b ∈ alg₂

namespace Square

variable (P : Square S T K)

def alt (a b : S) := P.left a * P.right b - P.left b * P.right a

def total (h : S) := P.left h + P.right h

/-- Proposition `rational` on the square, written in low coordinates.
The sign is positive since the original low degree is even. -/
def RationalSign (h : S) (e : ℕ) : Prop :=
  ∀ w ∈ P.low₂, P.total h ^ (e+e+1) * w = 0 →
    P.total h ^ (e+e) * w ∈ P.alg₂ →
    ∀ q : ℚ, P.tr₂ (w * (P.total h ^ (e+e) * w)) = (q : K) → 0 ≤ q

theorem pure_power (h a b : S) (e : ℕ)
    (ha : h^(e+1) * a = 0) (hb : h^(e+1) * b = 0) :
    P.total h ^ (e+e) * (P.left a * P.right b) =
      (e+e).choose e • (P.left (h^e * a) * P.right (h^e * b)) := by
  have hl : P.left h ^ (e+1) * (P.left a * P.right b) = 0 := by
    rw [← mul_assoc, ← map_pow, ← map_mul, ha, map_zero, zero_mul]
  have hr : P.right h ^ (e+1) * (P.left a * P.right b) = 0 := by
    rw [mul_left_comm, ← map_pow, ← map_mul, hb, map_zero, mul_zero]
  rw [total, power_top _ _ _ e e hl hr, map_mul, map_mul, map_pow, map_pow]
  congr 1
  ring

/-- The actual central-binomial Lefschetz action on the alternating tensor. -/
theorem alt_power (h a b : S) (e : ℕ)
    (ha : h^(e+1) * a = 0) (hb : h^(e+1) * b = 0) :
    P.total h ^ (e+e) * P.alt a b =
      (e+e).choose e • P.alt (h^e * a) (h^e * b) := by
  rw [alt, mul_sub, P.pure_power h a b e ha hb, P.pure_power h b a e hb ha,
    alt]
  simp only [nsmul_eq_mul, mul_sub]

theorem alt_primitive (h a b : S) (e : ℕ)
    (ha : h^(e+1) * a = 0) (hb : h^(e+1) * b = 0) :
    P.total h ^ (e+e+1) * P.alt a b = 0 := by
  have pure (x y : S) (hx : h^(e+1) * x = 0) (hy : h^(e+1) * y = 0) :
      P.total h ^ (e+e+1) * (P.left x * P.right y) = 0 := by
    apply power_beyond
    · rw [← mul_assoc, ← map_pow, ← map_mul, hx, map_zero, zero_mul]
    · rw [mul_left_comm, ← map_pow, ← map_mul, hy, map_zero, mul_zero]
  rw [alt, mul_sub, pure a b ha hb, pure b a hb ha, sub_zero]

/-- Product trace with the Lefschetz scaling proved above. -/
theorem alt_square (h a b : S) (e : ℕ)
    (ha : h^(e+1) * a = 0) (hb : h^(e+1) * b = 0) :
    P.tr₂ (P.alt a b * (P.total h ^ (e+e) * P.alt a b)) =
      ((e+e).choose e : K) * 2 *
        (P.tr (a * (h^e * a)) * P.tr (b * (h^e * b)) - P.tr (a * (h^e * b)) ^ 2) := by
  have pure (x y u v : S) :
      P.tr₂ (P.left x * P.right y * (P.left u * P.right v)) = P.tr (x*u) * P.tr (y*v) := by
    rw [← P.product, map_mul P.left, map_mul P.right]
    congr 1
    ring
  rw [P.alt_power h a b e ha hb, mul_smul_comm, map_nsmul, nsmul_eq_mul]
  simp only [alt, sub_mul, mul_sub, map_sub, pure, show b * (h^e * a) = a * (h^e * b) by ring]
  ring

/-- Lemma `wedge`. The two low representatives need not be algebraic.
The self-pairing of the second argument need not be rational. -/
theorem wedge [CharZero K] (h a b : S) (e : ℕ) (hsign : P.RationalSign h e)
    (ha : a ∈ P.low) (hb : b ∈ P.low)
    (ha' : h^(e+1) * a = 0) (hb' : h^(e+1) * b = 0)
    (hA : h^e * a ∈ P.alg) (hB : h^e * b ∈ P.alg)
    (haa : P.tr (a * (h^e * a)) = 0)
    (hab : ∃ q : ℚ, P.tr (a * (h^e * b)) = (q : K)) :
    P.tr (a * (h^e * b)) = 0 := by
  obtain ⟨q, hq⟩ := hab
  have hw : P.alt a b ∈ P.low₂ :=
    P.low₂.sub_mem (P.graded a ha b hb) (P.graded b hb a ha)
  have hW : P.total h ^ (e+e) * P.alt a b ∈ P.alg₂ := by
    rw [P.alt_power h a b e ha' hb']
    exact P.alg₂.nsmul_mem (P.alg₂.sub_mem
      (P.exterior _ hA _ hB) (P.exterior _ hB _ hA)) _
  have hn := hsign _ hw (P.alt_primitive h a b e ha' hb') hW
    (-(((e+e).choose e : ℚ) * 2 * q^2)) (by
      rw [P.alt_square h a b e ha' hb', haa, hq, sq q]
      push_cast
      ring)
  have hc : (0 : ℚ) < ((e+e).choose e : ℚ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hz : q = 0 := by
    by_contra hne
    exact (not_lt.mpr hn) (neg_lt_zero.mpr (mul_pos (mul_pos hc zero_lt_two) (sq_pos_of_ne_zero hne)))
  rw [hq, hz, Rat.cast_zero]

end Square

/-- The projective factor class D_L of `signs.tex`. -/
def delta (a z : S) (l : ℕ) : S := ∑ j ∈ range (l+1), (-a)^j * z^(l-j)

theorem kill_delta (a z : S) (l : ℕ) (ha : a^(l+1) = 0) (hz : z^(l+1) = 0) :
    (a+z) * delta a z l = 0 := by
  have H := geom_sum₂_mul (-a) z (l+1)
  rw [show -a-z = -(a+z) by ring, mul_neg, neg_pow, ha, mul_zero, hz,
    sub_zero, neg_eq_zero] at H
  rw [mul_comm]
  exact H

/-- Inputs for X times projective l-space. The integer k denotes n−2i.
`cycles` and `complements` consist of rational algebraic classes in the
specified degrees on X. The low and high pieces on the product are the
full cohomology in degrees 2i and 2(n+l)−2i, respectively. -/
structure ProjectiveData (R : Type*) [CommRing R] (P : Square S T K)
    (L : R) (k l : ℕ) where
  pull : R →+* S
  z : S
  topL : L^(l+1) = 0
  topZ : z^(l+1) = 0
  trace : R →+ K
  coefficient : ∀ a : R, ∀ j ≤ l, P.tr (pull a * z^j) = if j = l then trace a else 0
  cycles : Set R
  complements : Set R
  cup : ∀ y ∈ cycles, L^k * y ∈ complements
  rational : ∀ x ∈ cycles, ∀ b ∈ complements, ∃ q : ℚ, trace (x*b) = (q : K)
  algL : pull L ∈ P.alg
  algZ : z ∈ P.alg
  algLow : ∀ x ∈ cycles, pull x ∈ P.alg
  algHigh : ∀ b ∈ complements, pull b ∈ P.alg
  low_pull : ∀ x ∈ cycles, pull x ∈ P.low
  high : AddSubgroup S
  degree : ∀ b ∈ complements, ∀ j ≤ l, (-(pull L))^j * z^(l-j) * pull b ∈ high
  lefschetz : ∀ B ∈ high, ∃ y ∈ P.low, (pull L + z)^(k+l) * y = B

namespace ProjectiveData

variable {P : Square S T K} {L : R} {k l : ℕ} (X : ProjectiveData R P L k l)

def ample := X.pull L + X.z

def lift (b : R) := delta (X.pull L) X.z l * X.pull b

theorem primitive_lift (b : R) : X.ample * X.lift b = 0 := by
  rw [ample, lift, ← mul_assoc, kill_delta _ _ l (by rw [← map_pow, X.topL, map_zero])
    X.topZ, zero_mul]

theorem algebraic_lift (b : R) (hb : b ∈ X.complements) : X.lift b ∈ P.alg := by
  apply P.alg.mul_mem _ (X.algHigh b hb)
  apply P.alg.sum_mem
  intro j _
  exact P.alg.mul_mem (P.alg.pow_mem (P.alg.neg_mem X.algL) j) (P.alg.pow_mem X.algZ _)

theorem high_lift (b : R) (hb : b ∈ X.complements) : X.lift b ∈ X.high := by
  rw [lift, delta, sum_mul]
  exact X.high.sum_mem (fun j hj => X.degree b hb j (by
    have := mem_range.mp hj
    omega))

/-- The mixed pairing extracts the j=0 term of D_L. -/
theorem trace_lift (x b : R) : P.tr (X.pull x * X.lift b) = X.trace (x*b) := by
  rw [lift, delta, sum_mul, mul_sum, map_sum,
    sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
  · rw [pow_zero, one_mul, Nat.sub_zero, mul_comm (X.z^l), ← mul_assoc, ← map_mul,
      X.coefficient _ _ le_rfl, ite_eq_left rfl]
  intro j hj hj0
  have he : X.pull x * ((-(X.pull L))^j * X.z^(l-j) * X.pull b) =
      X.pull (x * (-L)^j * b) * X.z^(l-j) := by
    simp only [map_mul, map_pow, map_neg]
    ring
  have := mem_range.mp hj
  rw [he, X.coefficient _ _ (by omega), ite_eq_right (by omega)]

theorem primitive_pull (x : R) (hx : L^(k+1) * x = 0) :
    X.ample ^ (k+l+1) * X.pull x = 0 := by
  apply power_beyond
  · rw [← map_pow, ← map_mul, hx, map_zero]
  · rw [X.topZ, zero_mul]

/-- The diagonal pairing pays precisely the binomial coefficient. -/
theorem trace_power (x : R) (hx : L^(k+1) * x = 0) :
    P.tr (X.pull x * (X.ample ^ (k+l) * X.pull x)) =
      (k+l).choose k • X.trace (x * (L^k * x)) := by
  have hx' : X.pull L ^ (k+1) * X.pull x = 0 := by
    rw [← map_pow, ← map_mul, hx, map_zero]
  have hf : X.pull x * (X.pull L ^ k * X.z ^ l * X.pull x) =
      X.pull (x * (L^k * x)) * X.z^l := by
    simp only [map_mul, map_pow]
    ring
  rw [ample, power_top _ _ _ k l hx' (by rw [X.topZ, zero_mul]), mul_smul_comm,
    map_nsmul, hf, X.coefficient _ _ le_rfl, ite_eq_left rfl]

/-- Completion of Theorem `main`, forward implication. The sign input
concerns only the square of X times projective space. -/
theorem numeric_of_isotropic [CharZero K] (hsign : P.RationalSign X.ample (k+l))
    (x : R) (hx : x ∈ X.cycles) (hprim : L^(k+1) * x = 0)
    (hiso : X.trace (x * (L^k * x)) = 0) :
    ∀ b ∈ X.complements, X.trace (x*b) = 0 := by
  intro b hb
  obtain ⟨y, hy, he⟩ := X.lefschetz _ (X.high_lift b hb)
  change X.ample ^ (k+l) * y = X.lift b at he
  have hyp : X.ample ^ (k+l+1) * y = 0 := by
    rw [pow_succ', mul_assoc, he, X.primitive_lift]
  have hA : X.ample ^ (k+l) * X.pull x ∈ P.alg :=
    P.alg.mul_mem (P.alg.pow_mem (P.alg.add_mem X.algL X.algZ) _) (X.algLow x hx)
  have hB : X.ample ^ (k+l) * y ∈ P.alg := he.symm ▸ X.algebraic_lift b hb
  have haa : P.tr (X.pull x * (X.ample ^ (k+l) * X.pull x)) = 0 := by
    rw [X.trace_power x hprim, hiso, smul_zero]
  rw [← X.trace_lift x b, ← he]
  exact P.wedge X.ample (X.pull x) y (k+l) hsign (X.low_pull x hx) hy
    (X.primitive_pull x hprim) hyp hA hB haa (by
      rw [he, X.trace_lift]
      exact X.rational x hx b hb)

/-- For a primitive rational cycle, isotropy is equivalent to numerical triviality. -/
theorem isotropic_iff_numeric [CharZero K] (hsign : P.RationalSign X.ample (k+l))
    (x : R) (hx : x ∈ X.cycles) (hprim : L^(k+1) * x = 0) :
    X.trace (x * (L^k * x)) = 0 ↔ ∀ b ∈ X.complements, X.trace (x*b) = 0 :=
  ⟨X.numeric_of_isotropic hsign x hx hprim, fun h => h _ (X.cup x hx)⟩

/-- The radical on primitive rational cycles is exactly the numerical kernel.
Multiplication by the sign does not change this kernel. -/
theorem radical_iff_numeric [CharZero K] (hsign : P.RationalSign X.ample (k+l))
    (x : R) (hx : x ∈ X.cycles) (hprim : L^(k+1) * x = 0) :
    (∀ y ∈ X.cycles, L^(k+1) * y = 0 → X.trace (x * (L^k * y)) = 0) ↔
      ∀ b ∈ X.complements, X.trace (x*b) = 0 :=
  ⟨fun h => X.numeric_of_isotropic hsign x hx hprim (h x hx hprim),
    fun h y hy _ => h _ (X.cup y hy)⟩

end ProjectiveData

end Nilsson.Hodge

#print axioms Nilsson.Hodge.Square.alt_power
#print axioms Nilsson.Hodge.Square.alt_square
#print axioms Nilsson.Hodge.Square.wedge
#print axioms Nilsson.Hodge.ProjectiveData.trace_lift
#print axioms Nilsson.Hodge.ProjectiveData.trace_power
#print axioms Nilsson.Hodge.ProjectiveData.isotropic_iff_numeric
#print axioms Nilsson.Hodge.ProjectiveData.radical_iff_numeric
