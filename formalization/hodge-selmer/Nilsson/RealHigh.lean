module

public import Nilsson.RealCharacter

/-!
# Lemma high of real.tex

The signed high pairing need not be rational. A primitive eigenvector
on the auxiliary product produces a square in the algebra of all test
values. One extra projective line handles the boundary case e = 0.
-/

@[expose] public section
noncomputable section
namespace Nilsson.RealBounds

open Hodge Hodge.Auxiliary

variable {K : Type*} [Field K] [CharZero K] (G : Tests.System K)

def SquareSum (q : K) : Prop := ∃ x : testAlgebra G, x.val = q ∧ IsSumSq x

namespace SquareSum

theorem zero : SquareSum G 0 := ⟨0,rfl, IsSumSq.zero⟩

theorem rational (q : ℚ) (hq : 0 ≤ q) : SquareSum G (q:K) :=
  ⟨algebraMap ℚ (testAlgebra G) q, rfl, Exchange.rational_sos q hq⟩

variable {G} {q : K}

theorem scale (h : SquareSum G q) (c : ℚ) (hc : 0 ≤ c) : SquareSum G ((c:K)*q) := by
  obtain ⟨x,hx,hs⟩ := h
  obtain ⟨a,ha,ha'⟩ := rational G c hc
  exact ⟨a*x, by change a.val*x.val = _; rw [ha,hx], ha'.mul hs⟩

theorem of_test {r : K} (hr : r ∈ Set.range (includeTests G))
    (c : ℚ) (hc : 0 < c) (he : q = (c:K) * (r*r)) : SquareSum G q := by
  obtain ⟨x,rfl⟩ := hr
  rw [he]
  exact scale ⟨x*x,rfl,IsSumSq.mul_self _⟩ c hc.le

theorem mem (h : SquareSum G q) : q ∈ testAlgebra G := by
  obtain ⟨x,rfl,_⟩ := h
  exact x.property

theorem nonnegative (h : SquareSum G q) (χ : testAlgebra G →+* ℝ) :
    0 ≤ χ ⟨q,h.mem⟩ := by
  obtain ⟨x,rfl,hx⟩ := h
  exact Character.map_sos_nonneg χ hx

end SquareSum

/-- Stabilization by a projective line in the borderline range N = 2d. -/
theorem stabilize {R : Type} [CommRing R] [Algebra K R] {N d : ℕ}
    (h z C : R) (low : Submodule K R) (hz : z^2 = 0)
    (reg : Registration G R (N+1) (d+1) (h+z) (((d+1 : ℕ) : R) * (C*z)) low)
    (hN : N ≤ 2*d) (hd : d < N)
    (x : R) (hx : x ∈ low) (hn : x ≠ 0) (hp : h^(d+1)*x = 0)
    (t : K) (he : C*x = algebraMap K R t * (h^d*x)) :
    t ∈ Set.range (includeTests G) := by
  have hh := Hodge.pad h z x d hz hp
  apply reg.mem (by omega) (by omega) x hx hn hh.2
  rw [hh.1]
  calc
    _ = ((d+1 : ℕ) : R) * (C*x) * z := by ring
    _ = _ := by rw [he]; ring

/-- Input on T × (ℙ¹)^(2i) × ℙᵉ × ℙ¹, where N = 2i+e and d = N+e.
Here x is the low inverse image under h^e and q the scalar ∫ x h^e x.
Only its high image must pull back algebraically for registration. -/
structure High (R : Type) [CommRing R] [Algebra K R] (i e : ℕ) (q : K) where
  x : R
  h : R
  point : R
  vol : ℚ
  pos : 0 < vol
  vanish : h^(2*i+e+1) = 0
  volume : h^(2*i+e) = algebraMap K R (vol:K) * point
  primitive : h^(e+1)*x = 0
  trace : x * (h^e*x) = algebraMap K R q * point
  lines : Proper.Lines R (Fin i)
  z : R
  nil : z^(e+1) = 0
  nonzero : point * (z^e * pt lines) ≠ 0
  line : R
  line_nil : line^2 = 0
  low : Submodule K R
  first : x ∈ low
  second : x₀ lines ∈ low
  register : Registration G R (2*(2*i+e)+1) (2*i+e+e+1)
    (h+(lines.polarization+z)+line)
    (((2*i+e+e+1 : ℕ) : R) * ((h^e*x * ((lines.polarization+z)^e * x₀ lines))*line)) low

namespace High

variable {G} {R : Type} [CommRing R] [Algebra K R] {i e : ℕ} {q : K}
    (P : High G R i e q)

def H₀ := P.lines.polarization + P.z
def H := P.h + P.H₀
def a := P.h^e * P.x
def a₀ := P.H₀^e * x₀ P.lines
def point₀ := P.z^e * pt P.lines
def X := P.a * P.point₀
def Y := P.point * P.a₀
def cycle := P.a * P.a₀

def vol₀ (i e : ℕ) : ℚ :=
  ((2*i+e).choose (2*i) : ℚ) * ((2*i).factorial : ℚ)

theorem volume₀ : P.H₀^(2*i+e) = algebraMap K R (vol₀ i e : K) * P.point₀ ∧
    P.H₀^(2*i+e+1) = 0 := by
  have hx : P.lines.polarization^(2*i+1)*1 = 0 := by
    rw [mul_one, (Auxiliary.volume P.lines).2]
  have hz : P.z^(e+1)*1 = 0 := by rw [mul_one, P.nil]
  constructor
  · have he := power_top _ _ _ _ _ hx hz
    rw [mul_one, mul_one, nsmul_eq_mul, (Auxiliary.volume P.lines).1] at he
    rw [H₀, he, vol₀, point₀, Rat.cast_mul, Rat.cast_natCast, Rat.cast_natCast, map_mul,
      map_natCast, map_natCast]
    ring
  simpa only [H₀, mul_one] using power_beyond _ _ _ _ _ hx hz

omit [CharZero K] in
theorem primitive₀ : P.a₀ = P.z^e * x₀ P.lines ∧ P.H₀^(e+1)*x₀ P.lines = 0 := by
  have hx : P.lines.polarization^(0+1)*x₀ P.lines = 0 := by
    rw [pow_one, Auxiliary.primitive]
  have hz : P.z^(e+1)*x₀ P.lines = 0 := by rw [P.nil,zero_mul]
  constructor
  · simpa only [a₀,H₀,zero_add,Nat.choose_zero_right,one_smul,pow_zero,one_mul] using
      power_top _ _ _ _ _ hx hz
  simpa only [H₀,zero_add] using power_beyond _ _ _ _ _ hx hz

omit [CharZero K] in
theorem exchange₁ : P.cycle * P.x = algebraMap K R q * P.Y := by
  rw [cycle, mul_comm _ P.x, ← mul_assoc, a, P.trace, mul_assoc]
  rfl

omit [CharZero K] in
theorem exchange₂ : P.cycle * x₀ P.lines = algebraMap K R ((-2:K)^i) * P.X := by
  rw [cycle, P.primitive₀.1, mul_assoc, mul_assoc, ← sq, square, X, point₀,
    map_pow, map_neg, map_ofNat]
  ring

theorem separation (hi : 0 < i) :
    P.h^(2*i+e) * P.x = 0 ∧ P.h^(2*i+e)*x₀ P.lines ≠ 0 := by
  refine ⟨pow_mul_eq_zero_of_le (by omega) P.primitive,?_⟩
  rw [P.volume, mul_assoc]
  apply Exchange.faithful _ _ (Rat.cast_ne_zero.mpr P.pos.ne')
  intro hz
  apply P.nonzero
  have he := congrArg (· * x₀ P.lines) hz
  rw [mul_assoc, ← sq, square, mul_left_comm, zero_mul] at he
  have ht : P.point * pt P.lines = 0 :=
    (by
      by_contra hn
      have hh := Exchange.faithful (algebraMap K R) ((-2:K)^i)
        (pow_ne_zero _ (neg_ne_zero.mpr two_ne_zero)) _ hn
      rw [map_pow, map_neg, map_ofNat] at hh
      exact hh he)
  rw [mul_left_comm, ht, mul_zero]


def D₁ (i e : ℕ) : ℚ := ((2*i+e+e).choose e : ℚ) * vol₀ i e
def D₂ : ℚ := ((2*i+e+e).choose (2*i+e) : ℚ) * P.vol

theorem pos₁ (i e : ℕ) : 0 < D₁ i e :=
  mul_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
    (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
      (Nat.cast_pos.mpr (Nat.factorial_pos _)))

omit [CharZero K] in
theorem pos₂ : 0 < P.D₂ :=
  mul_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) P.pos

theorem first_power :
    P.H^(2*i+e+e)*P.x = algebraMap K R (D₁ i e : K) * P.X ∧
    P.H^(2*i+e+e+1)*P.x = 0 := by
  have hh : P.H₀^(2*i+e+1)*P.x = 0 := by rw [P.volume₀.2, zero_mul]
  have he := power_top _ _ _ _ _ P.primitive hh
  have hz := power_beyond _ _ _ _ _ P.primitive hh
  rw [add_comm e (2*i+e)] at he hz
  rw [H,he,hz,eq_self,and_true,nsmul_eq_mul,P.volume₀.1,D₁,Rat.cast_mul,Rat.cast_natCast,
    map_mul,map_natCast,X,a]
  ring

theorem second_power :
    P.H^(2*i+e+e)*x₀ P.lines = algebraMap K R (P.D₂ : K) * P.Y ∧
    P.H^(2*i+e+e+1)*x₀ P.lines = 0 := by
  have hh : P.h^(2*i+e+1)*x₀ P.lines = 0 := by rw [P.vanish, zero_mul]
  rw [H, power_top _ _ _ _ _ hh P.primitive₀.2, power_beyond _ _ _ _ _ hh P.primitive₀.2,
    eq_self,and_true,nsmul_eq_mul,P.volume,D₂,Rat.cast_mul,Rat.cast_natCast,map_mul,map_natCast,
    Y,a₀]
  ring

theorem eigenvalue (hi : 0 < i) (hq : q ≠ 0) (roots : ∀ r : K, ∃ t, t*t = r) :
    ∃ r₀ ∈ Set.range (includeTests G),
      r₀*r₀ * ((D₁ i e : K) * (P.D₂:K)) = q * (-2:K)^i := by
  have hn := mul_ne_zero (Rat.cast_ne_zero.mpr (pos₁ i e).ne' : (D₁ i e:K) ≠ 0)
    (Rat.cast_ne_zero.mpr P.pos₂.ne')
  obtain ⟨t,ht⟩ := roots ((q * (-2:K)^i) / ((D₁ i e : K) * (P.D₂:K)))
  have he := (eq_div_iff hn).mp ht
  obtain ⟨w, hw, hw0, hp, heig⟩ := Exchange.eigen (algebraMap K R) P.low.toAddSubgroup
    P.H P.cycle P.x (x₀ P.lines) P.X P.Y (P.h^(2*i+e)) (2*i+e+e)
    q ((-2:K)^i) (D₁ i e:K) (P.D₂:K) t
    (fun c => by rw [← Algebra.smul_def]; exact P.low.smul_mem c P.first)
    (fun c => by rw [← Algebra.smul_def]; exact P.low.smul_mem c P.second)
    (P.separation hi).1 (P.separation hi).2 P.first_power.2 P.second_power.2
    P.first_power.1 P.second_power.1 P.exchange₁ P.exchange₂ hq he
  exact ⟨t,stabilize G P.H P.line P.cycle P.low P.line_nil P.register
    (by omega) (by omega) w hw hw0 hp t heig,he⟩

/-- Lemma `high` in positive even low degree r = 2i. -/
theorem square_sum (hi : 0 < i) (roots : ∀ r : K, ∃ t, t*t = r) (P : High G R i e q) :
    SquareSum G ((-1:K)^i * q) := by
  by_cases hq : q = 0
  · rw [hq, mul_zero]
    exact SquareSum.zero G
  obtain ⟨t,ht,he⟩ := P.eigenvalue hi hq roots
  apply SquareSum.of_test ht (D₁ i e * P.D₂ / 2^i)
    (div_pos (mul_pos (pos₁ i e) P.pos₂) (pow_pos zero_lt_two _))
  rw [Rat.cast_div,Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat,div_mul_eq_mul_div,
    eq_div_iff (pow_ne_zero i two_ne_zero),mul_comm _ (t*t),he,neg_pow (2:K)]
  ring

end High

/-- In degree zero the low vector is scalar, the top algebraic trace
is rational and the volume is a positive rational. -/
theorem high_zero {V : Type*} [CommRing V] [Algebra K V] (tr : V →ₗ[K] K)
    (h x : V) (e : ℕ) (u : K) (hx : x = algebraMap K V u)
    (v : ℚ) (hv : 0 < v) (vol : tr (h^e) = (v:K))
    (q : ℚ) (hq : tr (h^e*x) = (q:K)) : SquareSum G (tr (x * (h^e*x))) := by
  have he : u*(v:K) = (q:K) := by
    rw [← hq, hx, mul_comm (h^e), ← Algebra.smul_def, map_smul, smul_eq_mul, vol]
  have hu := (eq_div_iff (Rat.cast_ne_zero.mpr hv.ne')).mpr he
  have htrace : tr (x * (h^e*x)) = ((q^2 / v : ℚ) : K) := by
    have hmul (z : V) : tr (x*z) = u * tr z := by
      rw [hx, ← Algebra.smul_def, map_smul, smul_eq_mul]
    rw [hmul, hq, hu, Rat.cast_div, Rat.cast_pow]
    ring
  rw [htrace]
  exact SquareSum.rational G _ (div_nonneg (sq_nonneg _) hv.le)

end Nilsson.RealBounds

#print axioms Nilsson.RealBounds.High.eigenvalue
#print axioms Nilsson.RealBounds.High.square_sum
#print axioms Nilsson.RealBounds.high_zero
