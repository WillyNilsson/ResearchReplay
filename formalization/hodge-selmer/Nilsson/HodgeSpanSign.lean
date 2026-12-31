module

public import Nilsson.HodgeSpanTrace

/-!
# Strict numerical sign from equal dimensions on coefficient spans

Proposition `span`. The two projective span dimensions are computed
from all lower pieces and their complements. Hard Lefschetz injectivity
yields a representative of the primitive lift in the coefficient span.
The trace calculation uses the projection formula on that span.
-/

@[expose] public section
noncomputable section
namespace Nilsson.Hodge.ProjectiveData

open Module Finset
open Submodule (span)

variable {R S T V K : Type*} [CommRing R] [CommRing S] [CommRing T] [CommRing V]
    [Field K] [CharZero K] [Algebra ℚ R] [Algebra K R] [Algebra K S]
    {P : Square S T K} {L : R} {k l i : ℕ}

/-- The algebraic pieces on X in codimensions j and n−j are `low j`
and `upper j`. The product pieces U and W on X × ℙˡ are in degrees
2i and 2(n+l-i). The ranks are the two projective bundle formulas.
The projection field expresses degree pairing against proper pushforward
followed by restriction to the complementary degree. -/
structure SpanData (X : ProjectiveData R P L k l) (d : Layer X.trace L k) (i : ℕ) where
  low : ℕ → Submodule ℚ R
  upper : ℕ → Submodule ℚ R
  low_cur : low i = d.A
  high_cur : upper i = d.C
  low_prev : low (i-1) = d.Z
  high_prev : upper (i-1) = d.D
  hard : ∀ j ≤ i, ∀ x ∈ span K (low j : Set R), L^(k+2*(i-j))*x = 0 → x = 0
  U : Submodule K S
  W : Submodule K S
  low_mem : ∀ y ∈ U, y ∈ P.low
  lift_mem : ∀ b ∈ X.complements, X.lift b ∈ W
  stable : ∀ y ∈ U, X.ample^(k+l)*y ∈ W
  hard_prod : ∀ y ∈ U, X.ample^(k+l)*y = 0 → y = 0
  rank_U : finrank K U = ∑ j ∈ range (i+1), finrank K (span K (low j : Set R))
  rank_W : finrank K W = ∑ j ∈ range (i+1), finrank K (span K (upper j : Set R))
  projection : ∀ y ∈ U, ∀ u v : ℕ, ∃ w ∈ span K (d.Z : Set R),
    ∀ a ∈ d.D, P.tr (y * X.pull L ^ u * X.z ^ v * X.pull a) = X.trace (a*w)

namespace SpanData

variable {X : ProjectiveData R P L k l} {d : Layer X.trace L k} (H : X.SpanData d i)

/-- The dimension hypothesis of `span`, on X alone. -/
def Equal : Prop := ∀ j ≤ i,
  finrank K (span K (H.low j : Set R)) = finrank K (span K (H.upper j : Set R))

omit [CharZero K] in
theorem prod_equal (h : H.Equal) : finrank K H.U = finrank K H.W := by
  rw [H.rank_U,H.rank_W]
  exact sum_congr rfl fun j hj => h j (Nat.le_of_lt_succ (mem_range.mp hj))

omit [CharZero K] in
theorem current (h : H.Equal) : SpanPower K d.A d.C (L^k) := by
  refine ⟨d.cup, ?_, ?_⟩
  · simpa only [H.low_cur, Nat.sub_self, mul_zero, add_zero] using H.hard i le_rfl
  · rw [← H.low_cur, ← H.high_cur]
    exact h i le_rfl

omit [CharZero K] in
theorem preceding (hi : 0 < i) (h : H.Equal) : SpanPower K d.Z d.D (L^(k+2)) := by
  refine ⟨fun z hz => (d.previous ⟨z,hz⟩).property, ?_, ?_⟩
  · simpa only [H.low_prev, show i-(i-1) = 1 by omega, mul_one] using
      H.hard (i-1) (Nat.sub_le _ _)
  · rw [← H.low_prev, ← H.high_prev]
    exact h (i-1) (Nat.sub_le _ _)

/-- The high lift of L^k x has a low representative whose self-pairing
recovers the required rational value after multiplying by the positive
binomial coefficient. No homological primitivity of x is needed. -/
theorem representative [FiniteDimensional K S] (h : H.Equal)
    (ht : ∀ (c : K) x, X.trace (c • x) = c * X.trace x)
    (x : d.A) (hx : x.val ∈ X.cycles) (hp : d.rise x ∈ d.M.high) :
    ∃ y ∈ P.low, X.ample^(k+l)*y = X.lift (L^k*x.val) ∧
      X.trace (x.val * (L^k*x.val)) =
        (k+l).choose k • P.tr (y * (X.ample^(k+l)*y)) := by
  obtain ⟨y,hy,he⟩ := onto_of_equal_spans H.U H.W _ H.stable H.hard_prod (H.prod_equal h)
    _ (H.lift_mem _ (X.cup _ hx))
  refine ⟨y, H.low_mem y hy, he, ?_⟩
  have htst (u v : ℕ) :
      P.tr (y * X.pull L ^ u * X.z ^ v * (X.pull L ^ (k+1) * X.pull x.val)) = 0 := by
    obtain ⟨w, hw, hw'⟩ := H.projection y hy u v
    rw [← map_pow X.pull L (k+1), ← map_mul X.pull, hw' (L^(k+1)*x.val) (d.rise x).property]
    exact vanishes_on_span ht (L^(k+1) * x.val) hp hw
  rw [← X.trace_lift x.val (L^k*x.val)]
  unfold lift at he ⊢
  rw [map_mul X.pull, map_pow X.pull] at he ⊢
  exact trace_identity_modulo P.tr (X.pull L) X.z (X.pull x.val) y k l X.topZ htst he

theorem semidefinite [FiniteDimensional K S] (hi : 0 < i) (h : H.Equal)
    (ht : ∀ (c : K) x, X.trace (c • x) = c * X.trace x)
    (hA : (d.A : Set R) = X.cycles)
    (roots : ∀ r : ℚ, r < 0 → ∃ t : K, t*t = (r:K))
    (base : SignProductData S V K P.low P.alg P.tr X.ample i (k+l))
    (hbase : base.Realized) (p : d.M.Pn) : 0 ≤ d.M.primitiveForm (d.B i) p p := by
  obtain ⟨x,hx⟩ := d.M.low.mkQ_surjective p.val
  have hx' : x.val ∈ X.cycles := by rw [← hA]; exact x.property
  have hb := X.cup _ hx'
  obtain ⟨q,hq⟩ := X.rational _ hx' _ hb
  obtain ⟨y,hy,he,hty⟩ := H.representative h ht x hx' (d.M.upper_mem p x hx)
  have hy' : X.ample^(k+l+1)*y = 0 := by
    rw [pow_succ', mul_assoc, he, X.primitive_lift]
  let c := (k+l).choose k
  have hc : 0 < c := Nat.choose_pos (by omega)
  have hq' : P.tr (y * (X.ample^(k+l)*y)) = ((q / c : ℚ) : K) := by
    rw [Rat.cast_div, Rat.cast_natCast, eq_div_iff (Nat.cast_ne_zero.mpr hc.ne'),
      mul_comm, ← nsmul_eq_mul]
    exact hty.symm.trans hq
  have hs := (base.certify hbase).rational hi roots y hy hy'
    (he.symm ▸ X.algebraic_lift _ hb) (q / c) hq'
  change 0 ≤ d.B i p.val p.val
  rw [← hx, d.B_mk, hq, rationalPart_cast]
  rw [← mul_div_assoc] at hs
  have hs' := mul_nonneg hs (show (0:ℚ) ≤ c from (Nat.cast_pos.mpr hc).le)
  rwa [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hc.ne')] at hs'

/-- Proposition `span` in positive codimension, with the geometric
inputs for the projective product and its cyclic auxiliary construction. -/
theorem positive [FiniteDimensional K S] [FiniteDimensional K R]
    (hi : 0 < i) (h : H.Equal)
    (ht : ∀ (c : K) x, X.trace (c • x) = c * X.trace x)
    (hA : (d.A : Set R) = X.cycles) (hC : (d.C : Set R) = X.complements)
    (hr : RationalTests X.trace d.Z d.D)
    (roots : ∀ r : ℚ, r < 0 → ∃ t : K, t*t = (r:K))
    (base : SignProductData S V K P.low P.alg P.tr X.ample i (k+l))
    (hbase : base.Realized) :
    Positive (M := d.M.Pn) (d.M.primitiveForm (d.B i)) := by
  have hr' : RationalTests X.trace d.A d.C := by
    intro a ha b hb
    exact X.rational a (by rw [← hA]; exact ha) b (by rw [← hC]; exact hb)
  let : FiniteDimensional ℚ (Numerical X.trace d.A d.C) := finite_numerical _ _ _ hr' ht
  exact d.numerical_sign_of_semidefinite i hr' (d.numPower_injective_of_span ht (H.current h))
    (d.numPrevious_surjective_of_span ht hr (H.preceding hi h))
    (H.semidefinite hi h ht hA roots base hbase)

end SpanData
end Nilsson.Hodge.ProjectiveData

#print axioms Nilsson.Hodge.ProjectiveData.SpanData.representative
#print axioms Nilsson.Hodge.ProjectiveData.SpanData.positive
