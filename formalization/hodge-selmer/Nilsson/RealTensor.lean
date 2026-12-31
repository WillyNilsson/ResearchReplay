module

public import Nilsson.RealHigh
public import Mathlib.LinearAlgebra.BilinearForm.TensorProduct

/-!
# The tensor sign in Lemma algsquare

A block carries an ordinary tensor space and two linear maps to the
cohomology of a product. The equations propagate under actual tensor
product, including the multinomial factor and the sign of the product
pairing. The resulting sign applies to arbitrary sums of pure tensors.
-/

@[expose] public section
noncomputable section
namespace Nilsson.RealTensor

open RealBounds
open LinearMap (BilinForm)
open scoped TensorProduct

variable {K R S T U V : Type*} [Field K] [CharZero K]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]

/-- At each step m times the product of the individual e_i! is e!.
The exponent r records the sum of the low degrees. -/
structure Block (K U R : Type*) [Field K] [AddCommGroup U] [Module K U]
    [CommRing R] [Algebra K R] where
  r : ℕ
  e : ℕ
  m : ℕ
  denom : ℕ
  factorial : m * denom = e.factorial
  h : R
  low : U →ₗ[K] R
  high : U →ₗ[K] R
  power : ∀ x, h^e * low x = (m:K) • high x
  primitive : ∀ x, h * high x = 0
  pairing : BilinForm K R
  g : BilinForm K U
  sign : ∀ x y, g x y = (-1:K)^(r/2) * pairing (low x) (high y)

namespace Block

variable (B : Block K U R)

omit [CharZero K] in
theorem pos : 0 < B.m := by
  have hp := B.factorial.symm ▸ Nat.factorial_pos B.e
  exact Nat.pos_of_mul_pos_right hp

omit [CharZero K] in
theorem kill (x : U) : B.h^(B.e+1) * B.low x = 0 := by
  rw [pow_succ', mul_assoc, B.power, mul_smul_comm, B.primitive, smul_zero]

end Block

/-- Künneth data on two product blocks. The last identity is the
ordinary Koszul rule for integration in factor order. -/
structure Pair (A : Block K U R) (B : Block K V S)
    (T : Type*) [CommRing T] [Algebra K T] where
  left : T
  right : T
  external : R →ₗ[K] S →ₗ[K] T
  first : ∀ a b, external (A.h * a) b = left * external a b
  second : ∀ a b, external a (B.h * b) = right * external a b
  pairing : BilinForm K T
  product : ∀ x y x' y', pairing (external (A.low x) (B.low y)) (external (A.high x') (B.high y')) =
    (-1:K)^(A.r*B.r) * (A.pairing (A.low x) (A.high x')) * (B.pairing (B.low y) (B.high y'))

omit [CharZero K] in
theorem parity (r s : ℕ) :
    (-1:K)^((r+s)/2) * (-1:K)^(r*s) = (-1:K)^(r/2) * (-1:K)^(s/2) := by
  rw [← pow_add, ← pow_add, neg_one_pow_eq_pow_mod_two,
    neg_one_pow_eq_pow_mod_two (r/2+s/2)]
  congr 1
  have he : r*s%2 = (r%2)*(s%2)%2 := Nat.mul_mod _ _ _
  rw [Nat.add_mod, he]
  have hr : r%2 = 0 ∨ r%2 = 1 := by omega
  have hs : s%2 = 0 ∨ s%2 = 1 := by omega
  rcases hr with hr|hr <;> rcases hs with hs|hs <;> rw [hr,hs] <;> omega

namespace Pair

variable {A : Block K U R} {B : Block K V S} (p : Pair A B T)

def low : U ⊗[K] V →ₗ[K] T :=
  TensorProduct.lift (p.external.compl₁₂ A.low B.low)

def high : U ⊗[K] V →ₗ[K] T :=
  TensorProduct.lift (p.external.compl₁₂ A.high B.high)

def mult (a b m n : ℕ) := (a+b).choose a * (m*n)

omit [CharZero K] in
theorem first_power (x : R) (y : S) (n : ℕ) :
    p.left^n * p.external x y = p.external (A.h^n*x) y := by
  induction n with
  | zero => rw [pow_zero, one_mul, pow_zero, one_mul]
  | succ n ih => rw [pow_succ', mul_assoc, ih, pow_succ' A.h, mul_assoc A.h, p.first]

omit [CharZero K] in
theorem second_power (x : R) (y : S) (n : ℕ) :
    p.right^n * p.external x y = p.external x (B.h^n*y) := by
  induction n with
  | zero => rw [pow_zero, one_mul, pow_zero, one_mul]
  | succ n ih => rw [pow_succ', mul_assoc, ih, pow_succ' B.h, mul_assoc B.h, p.second]

omit [CharZero K] in
theorem power (z : U ⊗[K] V) : (p.left+p.right)^(A.e+B.e) * p.low z =
    (mult A.e B.e A.m B.m : K) • p.high z := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, mul_add, smul_add, hx, hy]
  | tmul x y =>
    change (p.left+p.right)^(A.e+B.e) * p.external (A.low x) (B.low y) =
      _ • p.external (A.high x) (B.high y)
    have hl : p.left^(A.e+1) * p.external (A.low x) (B.low y) = 0 := by
      rw [p.first_power, A.kill, map_zero]
      rfl
    have hr : p.right^(B.e+1) * p.external (A.low x) (B.low y) = 0 := by
      rw [p.second_power, B.kill, map_zero]
    rw [Hodge.power_top _ _ _ _ _ hl hr, mul_assoc, p.second_power, p.first_power,
      A.power, B.power, map_smul p.external, LinearMap.smul_apply, map_smul, mult, Nat.cast_mul,
      Nat.cast_mul, mul_smul, mul_smul]
    simp only [Nat.cast_smul_eq_nsmul]

omit [CharZero K] in
theorem primitive (z : U ⊗[K] V) : (p.left+p.right) * p.high z = 0 := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, mul_add, hx, hy, add_zero]
  | tmul x y =>
    change (p.left+p.right) * p.external (A.high x) (B.high y) = 0
    rw [add_mul, ← p.first, ← p.second, A.primitive, B.primitive, map_zero, map_zero, add_zero]
    rfl

omit [CharZero K] in
theorem sign (x y : U ⊗[K] V) :
    (A.g.tmul B.g) x y = (-1:K)^((A.r+B.r)/2) * p.pairing (p.low x) (p.high y) := by
  induction x using TensorProduct.inductionOn with
  | add x z hx hz => simp only [map_add, LinearMap.add_apply, mul_add, hx, hz]
  | tmul x z =>
    induction y using TensorProduct.inductionOn with
    | add y v hy hv => simp only [map_add, mul_add, hy, hv]
    | tmul y v =>
      change B.g z v * A.g x y = _ *
        p.pairing (p.external (A.low x) (B.low z)) (p.external (A.high y) (B.high v))
      rw [p.product, A.sign, B.sign]
      conv_rhs => rw [← mul_assoc, ← mul_assoc, parity]
      ring

/-- An iterated product gives the ordinary tensor pairing on every
finite word, while the two maps land in the geometric product. -/
def tensor : Block K (U ⊗[K] V) T where
  r := A.r+B.r
  e := A.e+B.e
  m := mult A.e B.e A.m B.m
  denom := A.denom*B.denom
  factorial := by
    have hc := Nat.choose_mul_factorial_mul_factorial (n := A.e+B.e) (k := A.e) (by omega)
    rw [Nat.add_sub_cancel_left, ← A.factorial, ← B.factorial] at hc
    exact (by unfold mult; rw [← hc]; ring)
  h := p.left+p.right
  low := p.low
  high := p.high
  power := p.power
  primitive := p.primitive
  pairing := p.pairing
  g := A.g.tmul B.g
  sign := p.sign

end Pair

namespace Block

variable (B : Block K U R) (G : Tests.System K)

def normalized (x : U) : R := (B.m : K)⁻¹ • B.low x

theorem normalized_lift (x : U) : B.h^B.e * B.normalized x = B.high x := by
  rw [normalized, mul_smul_comm, B.power, inv_smul_smul₀ (Nat.cast_ne_zero.mpr B.pos.ne')]

theorem pairing_formula (x : U) :
    B.g x x = (B.m:K) * ((-1:K)^(B.r/2) * B.pairing (B.normalized x) (B.high x)) := by
  rw [B.sign, normalized, map_smul, LinearMap.smul_apply, smul_eq_mul,
    mul_left_comm, ← mul_assoc (B.m:K), mul_inv_cancel₀ (Nat.cast_ne_zero.mpr B.pos.ne'),
    one_mul]

/-- Hypotheses on the geometric class B.high x. In positive low degree
the auxiliary product is needed only for a primitive inverse image
of this particular algebraic class. In degree zero use the trace and
the volume of its variety. -/
structure Algebraic (x : U) : Prop where
  parity : Even B.r
  top : B.r = 0 →
    ∃ (tr : R →ₗ[K] K) (u : K) (v q : ℚ),
      B.normalized x = algebraMap K R u ∧ 0 < v ∧ tr (B.h^B.e) = (v:K) ∧
      tr (B.high x) = (q:K) ∧
      B.pairing (B.normalized x) (B.high x) = tr (B.normalized x * B.high x)
  aux : 0 < B.r → ∀ w : R, B.h^B.e * w = B.high x → B.h * B.high x = 0 →
    ∃ (S : Type) (_ : CommRing S) (_ : Algebra K S),
      Nonempty (High G S (B.r/2) B.e (B.pairing w (B.high x)))

/-- Lemma `algsquare` for every block, with arbitrary sums of pure tensors. -/
theorem algebraic_square (roots : ∀ r : K, ∃ t, t*t = r)
    (x : U) (data : B.Algebraic G x) : SquareSum G (B.g x x) := by
  have hn := B.normalized_lift x
  have hs : SquareSum G ((-1:K)^(B.r/2) * B.pairing (B.normalized x) (B.high x)) := by
    rcases Nat.eq_zero_or_pos B.r with hr | hr
    · obtain ⟨tr,u,v,q,hu,hv,ht,hq,hpair⟩ := data.top hr
      rw [hr, Nat.zero_div, pow_zero, one_mul, hpair, ← hn]
      exact high_zero G tr _ _ _ u hu v hv ht q (hn.symm ▸ hq)
    · obtain ⟨S,ring,alg,⟨H⟩⟩ := data.aux hr _ hn (B.primitive x)
      obtain ⟨m,hm⟩ := data.parity
      exact High.square_sum (by omega) roots H
  rw [B.pairing_formula]
  simpa only [Rat.cast_natCast] using hs.scale (B.m : ℚ) (Nat.cast_nonneg _)

end Block
end Nilsson.RealTensor

#print axioms Nilsson.RealTensor.Pair.tensor
#print axioms Nilsson.RealTensor.Block.algebraic_square
