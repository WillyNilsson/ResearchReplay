module

public import Nilsson.Proper

/-!
# The two-by-two primitive test

A common eigenvector construction for `real.tex` (Lemma `bounds`) and
`signs.tex` (Proposition `rational`).
-/

@[expose] public section
namespace Nilsson.Exchange

open Nilsson.Hodge
open Finset

variable {S A K : Type*} [CommRing S] [CommRing A] [Field K]

/-- A nonzero scalar cannot annihilate a nonzero vector, even in a ring
with zero divisors. -/
theorem faithful (ρ : K →+* S) (a : K) (ha : a ≠ 0) (v : S) (hv : v ≠ 0) :
    ρ a * v ≠ 0 := by
  intro h
  apply hv
  calc
    v = ρ a⁻¹ * (ρ a * v) := by rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ ha, map_one, one_mul]
    _ = 0 := by rw [h, mul_zero]

/-- The diagonal Lefschetz action and the anti-diagonal cycle action
produce a primitive eigenvector. The second off-diagonal entry b may
vanish. Separation is by a class Z which kills x and detects y. -/
theorem eigen (ρ : K →+* S) (low : AddSubgroup S)
    (H C x y X Y Z : S) (d : ℕ) (q b d₁ d₂ t : K)
    (hx : ∀ a, ρ a * x ∈ low) (hy : ∀ a, ρ a * y ∈ low)
    (hZx : Z*x = 0) (hZy : Z*y ≠ 0)
    (hpx : H^(d+1)*x = 0) (hpy : H^(d+1)*y = 0)
    (hHx : H^d*x = ρ d₁ * X) (hHy : H^d*y = ρ d₂ * Y)
    (hCx : C*x = ρ q * Y) (hCy : C*y = ρ b * X)
    (hq : q ≠ 0) (ht : t*t*(d₁*d₂) = q*b) :
    ∃ v ∈ low, v ≠ 0 ∧ H^(d+1)*v = 0 ∧ C*v = ρ t * (H^d*v) := by
  refine ⟨ρ (t*d₂)*x + ρ q*y, low.add_mem (hx _) (hy _), ?_, ?_, ?_⟩
  · intro h
    have hh := congrArg (Z * ·) h
    rw [mul_add, mul_left_comm Z _ x, hZx, mul_zero, zero_add, mul_left_comm, mul_zero] at hh
    exact faithful ρ q hq _ hZy hh
  · rw [mul_add, mul_left_comm _ _ x, mul_left_comm _ _ y, hpx, hpy, mul_zero, mul_zero,
      add_zero]
  · have h := congrArg ρ ht
    simp only [map_mul] at h
    rw [mul_add, mul_left_comm C _ x, mul_left_comm C _ y, hCx, hCy, mul_add (H^d),
      mul_left_comm (H^d) _ x, mul_left_comm (H^d) _ y, hHx, hHy, map_mul]
    calc
      _ = ρ t * ρ d₂ * ρ q * Y + (ρ q * ρ b) * X := by ring
      _ = _ := by rw [← h]; ring

/-- Rational sums of squares by clearing the denominator. -/
theorem rational_sos [Algebra ℚ A] (q : ℚ) (hq : 0 ≤ q) :
    IsSumSq (algebraMap ℚ A q) := by
  have he : q = ((q.num.toNat * q.den : ℕ) : ℚ) * ((q.den : ℚ)⁻¹ * (q.den : ℚ)⁻¹) := by
    have hd : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_ne_zero
    rw [Nat.cast_mul, ← Int.cast_natCast, Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq)]
    symm
    calc
      _ = (q.num : ℚ) * (q.den : ℚ)⁻¹ * ((q.den : ℚ) * (q.den : ℚ)⁻¹) := by ring
      _ = q := by rw [mul_inv_cancel₀ hd, mul_one, ← div_eq_mul_inv, Rat.num_div_den]
  rw [he, map_mul, map_natCast, map_mul]
  exact (IsSumSq.natCast _).mul (IsSumSq.mul_self _)

/-- Data on the two varieties S and T of Lemma `bounds`, represented on
their product. The cycle action is the graph/transpose input at (W).
Volumes and the transpose coefficient are given separately. -/
structure BoundData (R : Type*) [CommRing R] (p : K) (s : ℕ) (tests : Set K) where
  ρ : K →+* R
  h : R
  ξ : R
  Z : R
  x : R
  y : R
  X : R
  Y : R
  sep : R
  sepX : sep*x = 0
  sepY : sep*y ≠ 0
  d : ℕ
  t : ℕ
  hd : 0 < d
  ht : 0 < t
  hx : h^(d+1)*x = 0
  hξ : ξ^(t+1) = 0
  hy : ξ*y = 0
  hh : h^(d+t+1) = 0
  u : ℚ
  v : ℚ
  hu : 0 < u
  hv : 0 < v
  volT : h^d * ξ^t * x = ρ (u : K) * X
  volS : h^(d+t) * y = ρ (v : K) * Y
  graph : Z*x = Y
  transpose : Z*y = ρ (p / (2:K)^s) * X
  low : AddSubgroup R
  lowX : ∀ a, ρ a * x ∈ low
  lowY : ∀ a, ρ a * y ∈ low
  test : d+2*t < 2*(d+t) → d+t < d+2*t →
    ∀ w ∈ low, w ≠ 0 → (h+ξ)^(d+t+1)*w = 0 →
    ∀ a : K, Z*w = ρ a * ((h+ξ)^(d+t)*w) → a ∈ tests

variable [CharZero K]

/-- Construct the test value squaring to the desired rational multiple of p.
No nonvanishing hypothesis on p is needed. -/
theorem bound_test {p : K} {s : ℕ} {tests : Set K} (B : BoundData S p s tests)
    (roots : ∀ r : K, ∃ t, t*t = r) :
    ∃ r₀ ∈ tests, ∃ c : ℚ, 0 < c ∧ p = (c:K) * (r₀ * r₀) := by
  let d₁ : ℚ := ((B.d+B.t).choose B.d : ℚ) * B.u
  let d₂ := B.v
  have hd₁ : 0 < d₁ := mul_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) B.hu
  have hd₂ : 0 < d₂ := B.hv
  have h₁ : (d₁ : K) ≠ 0 := Rat.cast_ne_zero.mpr hd₁.ne'
  have h₂ : (d₂ : K) ≠ 0 := Rat.cast_ne_zero.mpr hd₂.ne'
  have htwo : (2 : K)^s ≠ 0 := pow_ne_zero s two_ne_zero
  have hxξ : B.ξ^(B.t+1)*B.x = 0 := by rw [B.hξ, zero_mul]
  have hyh : B.h^(B.d+B.t+1)*B.y = 0 := by rw [B.hh, zero_mul]
  have hyξ : B.ξ^(0+1)*B.y = 0 := by rw [pow_one, B.hy]
  have hHx : (B.h+B.ξ)^(B.d+B.t)*B.x = B.ρ (d₁:K) * B.X := by
    rw [power_top _ _ _ _ _ B.hx hxξ, B.volT, nsmul_eq_mul]
    dsimp [d₁]
    rw [Rat.cast_mul, Rat.cast_natCast, map_mul, map_natCast, mul_assoc]
  have hHy : (B.h+B.ξ)^(B.d+B.t)*B.y = B.ρ (d₂:K) * B.Y := by
    simpa only [add_zero, Nat.choose_self, one_smul, pow_zero, mul_one, B.volS] using
      power_top _ _ _ _ _ hyh hyξ
  obtain ⟨a, ha⟩ := roots ((p / 2^s) / ((d₁:K)*(d₂:K)))
  have he : a*a * ((d₁:K)*(d₂:K)) = 1 * (p / 2^s) := by
    rw [one_mul, ha, div_mul_cancel₀ _ (mul_ne_zero h₁ h₂)]
  obtain ⟨w, hw, hw0, hp, heig⟩ := eigen B.ρ B.low (B.h+B.ξ) B.Z B.x B.y B.X B.Y B.sep
    (B.d+B.t) 1 (p / 2^s) (d₁:K) (d₂:K) a B.lowX B.lowY B.sepX B.sepY
    (power_beyond _ _ _ _ _ B.hx hxξ) (power_beyond _ _ _ (B.d+B.t) 0 hyh hyξ) hHx hHy
    (by rw [B.graph, map_one, one_mul]) B.transpose one_ne_zero he
  have hd := B.hd
  have ht := B.ht
  refine ⟨a, B.test (by omega) (by omega) w hw hw0 hp a heig, 2^s*(d₁*d₂),
    mul_pos (pow_pos zero_lt_two _) (mul_pos hd₁ hd₂), ?_⟩
  rw [one_mul] at he
  rw [Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_mul]
  calc
    _ = (a*a * ((d₁:K)*(d₂:K))) * (2:K)^s := by rw [he, div_mul_cancel₀ _ htwo]
    _ = _ := by ring

/-- Lemma `bounds`, last implication. The two test equations, volume and
transpose data are supplied by the preceding geometric construction. -/
theorem bound_sos [Algebra ℚ A] (f : A →+* K) (hf : Function.Injective f)
    (roots : ∀ r : K, ∃ t, t*t = r) (P : A) (s : ℕ)
    (B : BoundData S (f P) s (Set.range f)) : IsSumSq P := by
  obtain ⟨_, ⟨x, rfl⟩, c, hc, he⟩ := bound_test B roots
  have h : P = algebraMap ℚ A c * (x*x) := by
    apply hf
    rw [map_mul, f.map_rat_algebraMap, map_mul]
    exact he
  rw [h]
  exact (rational_sos c hc.le).mul (IsSumSq.mul_self _)

/-- The projective products for distinct choices of test and sign may
have different cohomology rings. -/
structure BoundCase (p : K) (tests : Set K) where
  S : Type*
  [comm : CommRing S]
  s : ℕ
  data : BoundData S p s tests

theorem sos_of_case [Algebra ℚ A] (f : A →+* K) (hf : Function.Injective f)
    (roots : ∀ r : K, ∃ t, t*t = r) (P : A)
    (B : BoundCase (f P) (Set.range f)) : IsSumSq P := by
  let := B.comm
  exact bound_sos f hf roots P B.s B.data

/-- Composition of `proper`, both test constructions in `bounds` after
the transpose step, and `choice`. -/
theorem real_character [Algebra ℚ A] (f : A →+* K) (hf : Function.Injective f)
    (roots : ∀ r : K, ∃ t, t*t = r)
    (joint : ∀ (n : ℕ), 0 < n → ∀ y : Fin n → A, Nonempty (Proper.Joint (f ∘ y)))
    (s : Set A) (hgen : Algebra.adjoin ℚ s = ⊤)
    (cases : ∀ x ∈ s, ∃ a b : ℚ, 0 < b ∧
      Nonempty (BoundCase (f (algebraMap ℚ A a + algebraMap ℚ A b * x)) (Set.range f)) ∧
      Nonempty (BoundCase (f (algebraMap ℚ A a - algebraMap ℚ A b * x)) (Set.range f))) :
    Nonempty (A →+* ℝ) := by
  obtain ⟨t, ht⟩ := roots (-1)
  apply Proper.real_character f t ht joint s hgen
  intro x hx
  obtain ⟨a, b, hb, ⟨P⟩, ⟨M⟩⟩ := cases x hx
  exact ⟨a, b, hb, sos_of_case f hf roots _ P, sos_of_case f hf roots _ M⟩

end Nilsson.Exchange

#print axioms Nilsson.Exchange.eigen
#print axioms Nilsson.Exchange.rational_sos
#print axioms Nilsson.Exchange.bound_test
#print axioms Nilsson.Exchange.bound_sos
#print axioms Nilsson.Exchange.real_character
