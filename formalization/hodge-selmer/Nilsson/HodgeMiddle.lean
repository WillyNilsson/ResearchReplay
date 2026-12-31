module

public import Nilsson.HodgeSpanSign

/-!
# Reduction to adjacent degrees on an odd-dimensional product

For k > 0 the projective bundle of k copies of the ample line is
X × ℙ^(k−1), with polarization a+z. Use the actual projective sum
D_a on this product to reduce the complementary power to the middle
one-step map. Only the numerical product identities are needed.
-/

@[expose] public section
noncomputable section
namespace Nilsson.Hodge

open Module Finset

variable {S A B : Type*} [CommRing S] [AddCommGroup A] [Module ℚ A]
    [AddCommGroup B] [Module ℚ B]

/-- Numerical projection and multiplication data on X × ℙ^(k−1).
Here f takes a class of codimension i to its product with L^k.
The ambient product ring is S. -/
structure MiddleProduct (S : Type*) [CommRing S] (f : A →ₗ[ℚ] B) (i k : ℕ) where
  a : S
  z : S
  nil : z^k = 0
  low : A →+ S
  high : B →+ S
  power : ∀ x : A, a^k * low x = high (f x)
  piece : ℕ → AddSubgroup S
  degree : ∀ (x : A) (j : ℕ), j < k →
    (-a)^j * z^(k-1-j) * low x ∈ piece (i+(k-1))
  push : S →+ A
  coefficient : ∀ (x : A) (j : ℕ), j < k →
    push ((-a)^j * z^(k-1-j) * low x) = if j=0 then x else 0

namespace MiddleProduct

variable {f : A →ₗ[ℚ] B} {i k : ℕ} (p : MiddleProduct S f i k)

def Test : Prop := ∀ w ∈ p.piece (i+(k-1)), (p.a+p.z)*w = 0 → w = 0

theorem dimension (i k : ℕ) (hk : 0 < k) : (k+2*i)+(k-1) = 2*(i+(k-1))+1 := by omega

theorem recover (hk : 0 < k) (x : A) :
    p.push (delta p.a p.z (k-1) * p.low x) = x := by
  rw [delta, sum_mul, map_sum, Nat.sub_add_cancel hk,
    sum_eq_single_of_mem 0 (mem_range.mpr hk)]
  · rw [p.coefficient x 0 hk, ite_eq_left rfl]
  intro j hj hj0
  rw [p.coefficient _ _ (mem_range.mp hj), ite_eq_right hj0]

theorem primitive (hk : 0 < k) (x : A) (hx : f x = 0) :
    (p.a+p.z) * (delta p.a p.z (k-1) * p.low x) = 0 := by
  have he := geom_sum₂_mul (-p.a) p.z k
  rw [show -p.a - p.z = -(p.a+p.z) by ring, mul_neg, neg_pow, p.nil, sub_zero] at he
  rw [← mul_assoc, mul_comm (p.a+p.z), delta, Nat.sub_add_cancel hk]
  have hw := congrArg (· * p.low x) he
  rw [neg_mul, mul_assoc ((-1:S)^k), p.power, hx, map_zero, mul_zero, neg_eq_zero] at hw
  exact hw

/-- The nontrivial part of (a) ⇒ (b) in Theorem `equivalence`.
The dimension equation above identifies the single test as the
odd-dimensional middle map on the product. -/
theorem injective (hk : 0 < k) (h : p.Test) : Function.Injective f := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  have hm : delta p.a p.z (k-1) * p.low x ∈ p.piece (i+(k-1)) := by
    rw [delta, sum_mul, Nat.sub_add_cancel hk]
    exact (p.piece _).sum_mem fun j hj => p.degree x j (mem_range.mp hj)
  have he := h _ hm (p.primitive hk x hx)
  exact (p.recover hk x).symm.trans ((congrArg p.push he).trans (map_zero _))

theorem bijective [FiniteDimensional ℚ A] [FiniteDimensional ℚ B]
    (hd : finrank ℚ A = finrank ℚ B) (hk : 0 < k) (h : p.Test) : Function.Bijective f :=
  ⟨p.injective hk h, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp
    (p.injective hk h)⟩

end MiddleProduct

namespace Layer

variable {R K N U V : Type*} [CommRing R] [CommRing N] [CommRing U] [CommRing V]
    [Algebra ℚ R] [Algebra ℚ N] [Field K] [CharZero K] {tr : R →+ K}
    {L : R} {k : ℕ} (d : Layer tr L k)

/-- The remaining k=0 case is the identity in the middle degree. -/
theorem numPower_zero (hk : k = 0) (h : d.A = d.C) : Function.Injective d.numPower := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  obtain ⟨a,rfl⟩ := (numericallyZero tr d.A d.C).mkQ_surjective x
  have ha : d.power a ∈ numericallyZero tr d.C d.A :=
    (Submodule.Quotient.mk_eq_zero _).mp hx
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  intro b hb
  have he : tr (L^k * a.val * b) = 0 := ha b (h.symm ▸ hb)
  rwa [show L^k = 1 by rw [hk, pow_zero], one_mul] at he

/-- A degreewise conclusion using the middle tests on the current and
preceding projective products, and the numerical auxiliary construction
for the sign. All three geometric inputs are explicit. -/
theorem NumericalModel.sign_of_middle_tests {d : Layer tr L k} (m : d.NumericalModel N)
    (i : ℕ) (hi : 0 < i)
    (h : RationalTests tr d.A d.C) (h' : RationalTests tr d.Z d.D)
    [FiniteDimensional ℚ (Numerical tr d.A d.C)]
    [FiniteDimensional ℚ (Numerical tr d.Z d.D)]
    [FiniteDimensional ℚ (Numerical tr d.D d.Z)]
    (hm : k = 0 → d.A = d.C)
    (cur : 0 < k → ∃ p : MiddleProduct S d.numPower i k, p.Test)
    (prev : MiddleProduct U d.numPrevious (i-1) (k+2)) (hprev : prev.Test)
    (roots : ∀ r : ℚ, r < 0 → ∃ t : K, t*t = (r:K))
    (base : SignProductData N V K (Set.range m.low) ⊤ m.degree m.H i k)
    (hbase : base.Realized) :
    Positive (M := d.M.Pn) (d.M.primitiveForm (d.B i)) := by
  have hinj : Function.Injective d.numPower := by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · exact d.numPower_zero hk (hm hk)
    obtain ⟨p,hp⟩ := cur hk
    exact p.injective hk hp
  exact d.numerical_sign_of_semidefinite i h hinj
    (prev.bijective (numerical_finrank_eq _ _ _ h') (by omega) hprev).2
    (m.semidefinite_from_bundles i hi h roots base hbase)

end Layer
end Nilsson.Hodge

#print axioms Nilsson.Hodge.MiddleProduct.bijective
#print axioms Nilsson.Hodge.Layer.NumericalModel.sign_of_middle_tests
