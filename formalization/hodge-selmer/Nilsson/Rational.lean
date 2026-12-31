module

public import Nilsson.Exchange

/-!
# From forbidden primitive eigenvalues to the numerical radical

Proposition `rational` of signs.tex for positive i. We take one extra
projective line in all degrees, so the case k=0 has the same proof.
-/

@[expose] public section
namespace Nilsson.Hodge

open Finset
open Nilsson.Proper

variable {R S T U K : Type*} [CommRing R] [CommRing S] [CommRing T] [CommRing U]
    [Field K] [CharZero K] {i k : ℕ}

namespace Auxiliary

variable (L : Lines S (Fin i))

def x₀ := ∏ j, L.v j
def pt := ∏ j, L.p j

theorem square : x₀ L ^ 2 = (-2:S)^i * pt L := by
  rw [x₀, ← prod_pow]
  simp_rw [L.v_sq]
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, pt]

theorem primitive : L.polarization * x₀ L = 0 := by
  rw [Lines.polarization, sum_mul]
  apply sum_eq_zero
  intro j hj
  rw [x₀, ← mul_prod_erase univ L.v hj, ← mul_assoc, L.av, zero_mul]

theorem volume :
    L.polarization^(2*i) = ((2*i).factorial : S) * pt L ∧ L.polarization^(2*i+1) = 0 := by
  simpa only [Lines.polarization, pt, card_univ, Fintype.card_fin] using L.top univ

end Auxiliary

open Auxiliary

/-- Adding the hyperplane of an extra projective line works in every degree. -/
theorem pad (h z x : S) (m : ℕ) (hz : z^2 = 0) (hx : h^(m+1)*x = 0) :
    (h+z)^(m+1) * x = ((m+1 : ℕ) : S) * (h^m*x*z) ∧ (h+z)^(m+1+1)*x = 0 := by
  have hz' : z^(1+1)*x = 0 := by rw [hz, zero_mul]
  refine ⟨?_, power_beyond _ _ _ _ _ hx hz'⟩
  rw [power_top _ _ _ _ _ hx hz', Nat.choose_succ_self_right, pow_one, nsmul_eq_mul]
  ring

/-- Inputs for the product of the original space with one extra projective
line and 2i further projective lines. The original dimension is k+2i. -/
structure SignProductData (R S K : Type*) [CommRing R] [CommRing S] [Field K]
    (low : Set R) (alg : Subring R) (tr : R →+ K) (h : R) (i k : ℕ) where
  pull : R →+* S
  ρ : K →+* S
  z : S
  zz : z^2 = 0
  L : Lines S (Fin i)
  point : S
  vol : ℚ
  pos : 0 < vol
  vanish : h^(k+2*i+1) = 0
  volume : (pull h)^(k+2*i) = ρ (vol:K) * point
  trace : ∀ x ∈ low, pull (x * (h^k*x)) = ρ (tr (x * (h^k*x))) * point
  top_ne : point * z * pt L ≠ 0
  input : AddSubgroup S
  left : ∀ x ∈ low, ∀ c, ρ c * pull x ∈ input
  right : ∀ c, ρ c * x₀ L ∈ input
  cycles : ℕ → AddSubgroup S
  cup : ∀ {a b : S} {m n}, a ∈ cycles m → b ∈ cycles n → a*b ∈ cycles (m+n)
  unit : 1 ∈ cycles 0
  high : ∀ x ∈ low, h^k*x ∈ alg → pull (h^k*x) ∈ cycles (k+i)
  line : z ∈ cycles 1
  lineZ : ∀ j, L.z j ∈ cycles 1
  lineW : ∀ j, L.w j ∈ cycles 1

/-- The product data together with the primitive eigenvalue obstruction. -/
structure SignProduct (R S K : Type*) [CommRing R] [CommRing S] [Field K]
    (low : Set R) (alg : Subring R) (tr : R →+ K) (h : R) (i k : ℕ)
    extends SignProductData R S K low alg tr h i k where
  forbidden :
    let d := k+1+2*i
    let H := pull h + z + L.polarization
    d+2*i < 2*d → d < d+2*i →
    ∀ C ∈ cycles d, ∀ u ∈ input, u ≠ 0 → H^(d+1)*u = 0 →
    ∀ t : K, C*u = ρ t * (H^d*u) → ∀ r : ℚ, r < 0 → t*t ≠ (r:K)

namespace SignProduct

variable {low : Set R} {alg : Subring R} {tr : R →+ K} {h : R}
    (P : SignProduct R S K low alg tr h i k)

def H := P.pull h + P.z + P.L.polarization
def C (x : R) := P.pull (h^k*x) * P.z * x₀ P.L
def X (x : R) := P.pull (h^k*x) * P.z * pt P.L
def Y := P.point * P.z * x₀ P.L

def D₁ (i k : ℕ) : ℚ :=
  ((k+1+2*i).choose (k+1) : ℚ) * ((2*i).factorial : ℚ) * ((k+1 : ℕ) : ℚ)

def D₂ : ℚ := ((k+2*i+1 : ℕ) : ℚ) * P.vol

omit [CharZero K] in
theorem C_alg (x : R) (hx : x ∈ low) (ha : h^k*x ∈ alg) :
    P.C x ∈ P.cycles (k+1+2*i) := by
  have part (s : Finset (Fin i)) : (∏ j ∈ s, P.L.v j) ∈ P.cycles s.card := by
    induction s using Finset.induction_on with
    | empty => simpa using P.unit
    | @insert j s hj ih =>
      rw [prod_insert hj, card_insert_of_notMem hj, add_comm]
      exact P.cup ((P.cycles 1).sub_mem (P.lineZ j) (P.lineW j)) ih
  have hh := P.cup (P.cup (P.high x hx ha) P.line) (part univ)
  rw [card_univ, Fintype.card_fin, show k+i+1+i = k+1+2*i by omega] at hh
  exact hh

theorem left_power (x : R) (hx : h^(k+1)*x = 0) :
    P.H^(k+1+2*i) * P.pull x = P.ρ (D₁ i k : K) * P.X x ∧
    P.H^(k+1+2*i+1) * P.pull x = 0 := by
  have hp := pad (P.pull h) P.z (P.pull x) k P.zz
    (by rw [← map_pow, ← map_mul, hx, map_zero])
  have hv : P.L.polarization^(2*i+1) * P.pull x = 0 := by rw [(Auxiliary.volume P.L).2, zero_mul]
  refine ⟨?_, power_beyond _ _ _ _ _ hp.2 hv⟩
  rw [H, power_top _ _ _ _ _ hp.2 hv, mul_right_comm _ _ (P.pull x), hp.1,
    (Auxiliary.volume P.L).1, nsmul_eq_mul, D₁, X]
  simp only [Rat.cast_mul, Rat.cast_natCast, map_mul, map_natCast, map_pow]
  ring

theorem right_power :
    P.H^(k+1+2*i) * x₀ P.L = P.ρ (P.D₂ : K) * P.Y ∧
    P.H^(k+1+2*i+1) * x₀ P.L = 0 := by
  have hp := pad (P.pull h) P.z 1 (k+2*i) P.zz
    (by rw [mul_one, ← map_pow, P.vanish, map_zero])
  simp only [mul_one, P.volume] at hp
  have hA : (P.pull h + P.z)^(k+2*i+1+1) * x₀ P.L = 0 := by rw [hp.2, zero_mul]
  have hB : P.L.polarization^(0+1) * x₀ P.L = 0 := by rw [pow_one, primitive]
  rw [show k+1+2*i = k+2*i+1 by omega]
  refine ⟨?_, power_beyond _ _ _ (k+2*i+1) 0 hA hB⟩
  rw [H, power_top _ _ _ (k+2*i+1) 0 hA hB, Nat.choose_self, one_smul,
    pow_zero, mul_one, hp.1, Y, D₂]
  simp only [Rat.cast_mul, Rat.cast_natCast, map_mul, map_natCast]
  ring

omit [CharZero K] in
theorem C_left (x : R) (hx : x ∈ low) (q : ℚ) (hq : tr (x * (h^k*x)) = (q:K)) :
    P.C x * P.pull x = P.ρ (q:K) * P.Y := by
  have he := P.trace x hx
  rw [hq, map_mul P.pull] at he
  rw [C, Y]
  calc
    _ = (P.pull x * P.pull (h^k*x)) * P.z * x₀ P.L := by ring
    _ = _ := by rw [he]; ring

omit [CharZero K] in
theorem C_right (x : R) :
    P.C x * x₀ P.L = P.ρ ((-2:K)^i) * P.X x := by
  rw [C, mul_assoc, ← sq, square, X, map_pow, map_neg, map_ofNat]
  ring

theorem detect : (P.pull h)^(k+2*i) * x₀ P.L ≠ 0 := by
  have hp : P.point * x₀ P.L ≠ 0 := by
    intro he
    apply Exchange.faithful P.ρ ((-2:K)^i) (pow_ne_zero _ (neg_ne_zero.mpr two_ne_zero))
      _ P.top_ne
    rw [map_pow, map_neg, map_ofNat]
    calc
      _ = P.point * P.z * ((-2:S)^i * pt P.L) := by ring
      _ = P.point * x₀ P.L * P.z * x₀ P.L := by rw [← square]; ring
      _ = 0 := by rw [he, zero_mul, zero_mul]
  rw [P.volume, mul_assoc]
  exact Exchange.faithful _ _ (Rat.cast_ne_zero.mpr P.pos.ne') _ hp

/-- Proposition `rational` from the forbidden-eigenvalue input. -/
theorem rational (P : SignProduct R S K low alg tr h i k) (hi : 0 < i)
    (roots : ∀ r : ℚ, r < 0 → ∃ t : K, t*t = (r:K)) (x : R) (hx : x ∈ low)
    (hp : h^(k+1)*x = 0) (ha : h^k*x ∈ alg)
    (q : ℚ) (hq : tr (x * (h^k*x)) = (q:K)) : 0 ≤ (-1:ℚ)^i * q := by
  by_contra! hneg
  have hq0 : q ≠ 0 := by intro he; rw [he, mul_zero] at hneg; exact lt_irrefl _ hneg
  have hnum : q * (-2:ℚ)^i < 0 := by
    rw [show (-2:ℚ) = -1 * 2 by ring, mul_pow]
    convert mul_neg_of_pos_of_neg (pow_pos (zero_lt_two : (0:ℚ) < 2) i) hneg using 1
    ring
  have hd₁ : 0 < D₁ i k := mul_pos
    (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) (Nat.cast_pos.mpr (Nat.factorial_pos _)))
    (Nat.cast_pos.mpr (by omega))
  have hd₂ : 0 < P.D₂ := mul_pos (Nat.cast_pos.mpr (by omega)) P.pos
  have hr := div_neg_of_neg_of_pos hnum (mul_pos hd₁ hd₂)
  obtain ⟨t, ht⟩ := roots _ hr
  have hden : (D₁ i k : K) * (P.D₂ : K) ≠ 0 :=
    mul_ne_zero (Rat.cast_ne_zero.mpr hd₁.ne') (Rat.cast_ne_zero.mpr hd₂.ne')
  have ht0 := ht
  rw [Rat.cast_div, Rat.cast_mul, Rat.cast_mul, Rat.cast_pow, Rat.cast_neg, Rat.cast_ofNat] at ht
  have hkill : (P.pull h)^(k+2*i) * P.pull x = 0 := by
    apply pow_mul_eq_zero_of_le (show k+1 ≤ k+2*i by omega)
    rw [← map_pow, ← map_mul, hp, map_zero]
  have hl := P.left_power x hp
  have hr' := P.right_power
  obtain ⟨u, hu, hu0, hpu, heu⟩ := Exchange.eigen P.ρ P.input P.H (P.C x) (P.pull x) (x₀ P.L)
    (P.X x) P.Y ((P.pull h)^(k+2*i)) (k+1+2*i) (q:K) ((-2:K)^i)
    (D₁ i k:K) (P.D₂:K) t (P.left x hx) P.right hkill P.detect hl.2 hr'.2 hl.1 hr'.1
    (P.C_left x hx q hq) (P.C_right x) (Rat.cast_ne_zero.mpr hq0) ((eq_div_iff hden).mp ht)
  exact P.forbidden (by omega) (by omega) _ (P.C_alg x hx ha) _ hu hu0 hpu t heu _ hr ht0

end SignProduct

/-- Obtain exactly the sign required for the alternating square. -/
theorem Square.sign_from_forbidden (P : Square S T K) (h : S) (e : ℕ)
    (i : ℕ) (hi : 0 < i) (heven : Even i)
    (roots : ∀ r : ℚ, r < 0 → ∃ t : K, t*t = (r:K))
    (B : SignProduct T U K P.low₂ P.alg₂ P.tr₂ (P.total h) i (e+e)) :
    P.RationalSign h e := by
  intro w hw hp ha q hq
  simpa only [heven.neg_one_pow, one_mul] using B.rational hi roots w hw hp ha q hq

/-- From Lemma `forbidden` on the auxiliary product to the entire
radical identification in Theorem `main`, for positive even square index. -/
theorem ProjectiveData.radical_from_forbidden {P : Square S T K} {L : R} {l : ℕ}
    (X : ProjectiveData R P L k l) (i : ℕ) (hi : 0 < i) (heven : Even i)
    (roots : ∀ r : ℚ, r < 0 → ∃ t : K, t*t = (r:K))
    (B : SignProduct T U K P.low₂ P.alg₂ P.tr₂ (P.total X.ample) i ((k+l)+(k+l)))
    (x : R) (hx : x ∈ X.cycles) (hprim : L^(k+1) * x = 0) :
    (∀ y ∈ X.cycles, L^(k+1) * y = 0 → X.trace (x * (L^k * y)) = 0) ↔
      ∀ b ∈ X.complements, X.trace (x*b) = 0 :=
  X.radical_iff_numeric (P.sign_from_forbidden _ _ i hi heven roots B) x hx hprim

/-- The nonnegative signed rational value, its exact zero set and the
radical, together for a primitive class of positive codimension. The
first product uses the rational cycles themselves as its low set. -/
theorem ProjectiveData.sign_and_radical {V : Type*} [CommRing V]
    {P : Square S T K} {L : R} {l : ℕ} (X : ProjectiveData R P L k l)
    (i : ℕ) (hi : 0 < i)
    (roots : ∀ r : ℚ, r < 0 → ∃ t : K, t*t = (r:K))
    (base : SignProduct R V K X.cycles ⊤ X.trace L i k)
    (double : SignProduct T U K P.low₂ P.alg₂ P.tr₂ (P.total X.ample) (i+i) ((k+l)+(k+l)))
    (x : R) (hx : x ∈ X.cycles) (hprim : L^(k+1) * x = 0) :
    ∃ q : ℚ, X.trace (x * (L^k * x)) = (q:K) ∧ 0 ≤ (-1:ℚ)^i*q ∧
      ((-1:ℚ)^i*q = 0 ↔ ∀ b ∈ X.complements, X.trace (x*b) = 0) ∧
      ((∀ y ∈ X.cycles, L^(k+1) * y = 0 → X.trace (x * (L^k * y)) = 0) ↔
        ∀ b ∈ X.complements, X.trace (x*b) = 0) := by
  obtain ⟨q, hq⟩ := X.rational x hx _ (X.cup x hx)
  have sign := P.sign_from_forbidden X.ample (k+l) (i+i) (by omega) ⟨i, rfl⟩ roots double
  refine ⟨q, hq, base.rational hi roots x hx hprim (by trivial) q hq, ?_,
    X.radical_iff_numeric sign x hx hprim⟩
  rw [← X.isotropic_iff_numeric sign x hx hprim, hq, Rat.cast_eq_zero, mul_eq_zero]
  exact or_iff_right (pow_ne_zero i (neg_ne_zero.mpr one_ne_zero))

end Nilsson.Hodge

#print axioms Nilsson.Hodge.SignProduct.rational
#print axioms Nilsson.Hodge.Square.sign_from_forbidden
#print axioms Nilsson.Hodge.ProjectiveData.radical_from_forbidden
#print axioms Nilsson.Hodge.ProjectiveData.sign_and_radical
