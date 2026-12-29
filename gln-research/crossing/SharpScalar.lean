import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Scalar deductions for the sharp four-site inequality.
The spectral and metric inputs, the differential estimate, and the weak
minimum principle are proved or cited in SharpCrossing.tex. Here the
resulting pointwise polynomial bound is a hypothesis.
-/
set_option autoImplicit false
noncomputable section
namespace SharpCrossing

/-- Turn the two projections bounded by 1 and by D in sum into a trace bound. -/
theorem traceCap {u v D : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hu' : u ≤ 1) (hv' : v ≤ 1) (hs : u + v ≤ D) :
    u^2 + v^2 ≤ 1 + (D - 1)^2 := by
  rcases le_total (u+v) 1 with h|h
  · nlinarith only [h, mul_nonneg hu (sub_nonneg.mpr hu'),
      mul_nonneg hv (sub_nonneg.mpr hv'), sq_nonneg (D-1)]
  · nlinarith only [mul_nonneg (sub_nonneg.mpr hu') (sub_nonneg.mpr hv'),
      mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ D+u+v-2 by linarith)]

def barrier (X Y : ℝ) : ℝ :=
  (1-X^2)*(1-Y^2)*(4/7+(X^2+Y^2)/14)

/-- Scalar lower estimate on the polynomial barrier on the unit square. -/
theorem barrierLower {X Y : ℝ} (hx : X^2 ≤ 1) (hy : Y^2 ≤ 1) :
    (4/7)*(1-X^2-Y^2) ≤ barrier X Y := by
  unfold barrier
  linarith only [sq_nonneg (X*Y), mul_nonneg
    (mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy))
    (add_nonneg (sq_nonneg X) (sq_nonneg Y))]

/-- Dominating the mixed term avoids any assumption of opposite side equality. -/
theorem mixed {M P X Y : ℝ} (hm : -(4-P) ≤ M) (hm' : M ≤ 4-P) :
    M*X*Y ≤ (4-P)/2*(X^2+Y^2) := by
  linarith only [mul_nonneg (sub_nonneg.mpr hm) (sq_nonneg (X-Y)),
    mul_nonneg (sub_nonneg.mpr hm') (sq_nonneg (X+Y))]

theorem coeff {D P Q : ℝ} (hD : D ≤ 2) (hP : P ≤ 4)
    (hq : Q = P/4 - (1+(D-1)^2)/2) :
    D^2+(4-P)/2+16*Q/7 ≤ 4 := by
  linarith only [hP,hq,mul_nonneg (sub_nonneg.mpr hD)
    (show 0 ≤ 2-D/7 by linarith only [hD])]

/-- Evaluate the gap estimate at the center displaced by the linear terms. -/
theorem removeLinear {S P M L K Q D p q : ℝ}
    (hD : D ≤ 2) (hP : P ≤ 4) (hp : p^2 ≤ D^2) (hq : q^2 ≤ D^2)
    (hm : -(4-P) ≤ M) (hm' : M ≤ 4-P)
    (hl : L^2 ≤ 64) (hk : K^2 ≤ 64)
    (he : Q = P/4 - (1+(D-1)^2)/2) (hq0 : 0 ≤ Q)
    (gap : ∀ X Y : ℝ, X^2 ≤ 1 → Y^2 ≤ 1 →
      4*Q*barrier X Y ≤ S-P+L*X+K*Y+M*X*Y+p^2*X^2+q^2*Y^2) :
    16*Q/7 ≤ S-P-(L^2+K^2)/16 := by
  have bound (X Y : ℝ) (hx : X^2 ≤ 1) (hy : Y^2 ≤ 1) :
      16*Q/7 ≤ S-P+L*X+K*Y+4*(X^2+Y^2) := by
    linarith only [gap X Y hx hy, mixed (X:=X) (Y:=Y) hm hm',
      mul_le_mul_of_nonneg_left (barrierLower hx hy) hq0,
      mul_le_mul_of_nonneg_right hp (sq_nonneg X),
      mul_le_mul_of_nonneg_right hq (sq_nonneg Y),
      mul_le_mul_of_nonneg_right (coeff hD hP he) (add_nonneg (sq_nonneg X) (sq_nonneg Y))]
  linarith only [bound (-L/8) (-K/8) (by linarith only [hl]) (by linarith only [hk])]

theorem onePair {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (h : a+c ≤ 2) :
    a^2+c^2-(a+c)^2*(a-c)^2/8 ≤ 2 := by
  have h₁ : 0 ≤ 4-(a+c)^2 := by nlinarith only [h,ha,hc]
  have h₂ : 0 ≤ 4-(a-c)^2 := by nlinarith only [h₁,mul_nonneg ha hc]
  linarith only [mul_nonneg h₁ h₂]

theorem coefficientRange {z : ℝ} (hl : -8 ≤ z) (hu : z ≤ 8) : z^2 ≤ 64 := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]

/-- Normalized quadratic strengthening. The gap input is required only when Q is positive. -/
theorem quadratic {a b c d p q D Q : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hh : a+c ≤ 2) (hv : b+d ≤ 2)
    (hp : p^2 ≤ D^2) (hq : q^2 ≤ D^2) (hD : D ≤ 2)
    (hr : p^2+q^2 ≤ a^2+c^2+2*b*d) (hr' : p^2+q^2 ≤ b^2+d^2+2*a*c)
    (he : Q = (p^2+q^2)/4 - (1+(D-1)^2)/2)
    (gap : 0 < Q → ∀ X Y : ℝ, X^2 ≤ 1 → Y^2 ≤ 1 →
      4*Q*barrier X Y ≤ a^2+b^2+c^2+d^2-(p^2+q^2) +
        (b^2+c^2-a^2-d^2)*X + (a^2+b^2-c^2-d^2)*Y +
        (b^2+d^2-a^2-c^2)*X*Y + p^2*X^2 + q^2*Y^2) :
    p^2+q^2 ≤ 4 - 8/11*D*(2-D) := by
  have huh : (a+c)^2 ≤ 4 := by nlinarith only [ha,hc,hh]
  have huv : (b+d)^2 ≤ 4 := by nlinarith only [hb,hd,hv]
  have hP : p^2 + q^2 ≤ 4 := by linarith only [hr,hr',huh,huv]
  rcases le_or_gt Q 0 with h|h
  · linarith only [he,hP,h]
  have hm : -(4-(p^2+q^2)) ≤ b^2+d^2-a^2-c^2 := by linarith only [hr',huh]
  have hm' : b^2+d^2-a^2-c^2 ≤ 4-(p^2+q^2) := by linarith only [hr,huv]
  have hh' : a^2+c^2 ≤ 4 := by linarith only [huh,mul_nonneg ha hc]
  have hv' : b^2+d^2 ≤ 4 := by linarith only [huv,mul_nonneg hb hd]
  have hl : (b^2+c^2-a^2-d^2)^2 ≤ 64 := by
    apply coefficientRange <;> linarith only [hh',hv',sq_nonneg a,sq_nonneg b,sq_nonneg c,sq_nonneg d]
  have hk : (a^2+b^2-c^2-d^2)^2 ≤ 64 := by
    apply coefficientRange <;> linarith only [hh',hv',sq_nonneg a,sq_nonneg b,sq_nonneg c,sq_nonneg d]
  have main := removeLinear (S:=a^2+b^2+c^2+d^2) hD hP hp hq hm hm' hl hk he h.le (gap h)
  linarith only [he,main,onePair ha hc hh,onePair hb hd hv]

/-- The complete-graph constraint controls small D, even with unequal diagonals. -/
theorem lowRange {p q D n : ℝ}
    (h₁ : 0 ≤ p) (h₂ : 0 ≤ q) (h₃ : p ≤ D) (h₄ : q ≤ D)
    (hn : 0 ≤ n) (hres : 2*(p^2+q^2) ≤ 4+n^2)
    (hk : p+q+2+n ≤ 4*D)
    (hbig : (2+2/5*D)^2 < 2*(p^2+q^2)) :
    25/16 < D := by
  have hd : 0 ≤ D := h₁.trans h₃
  have hpx : p^2 ≤ D^2 := by nlinarith only [h₁,h₃]
  have hqx : q^2 ≤ D^2 := by nlinarith only [h₂,h₄]
  have hmin : 5/4 < D := by
    by_contra! h
    linarith only [hbig,hpx,hqx,mul_nonneg (sub_nonneg.mpr h)
      (show 0 ≤ 2+12/5*D by linarith only [hd])]
  by_contra! h
  have hline : (7/10+16/25*D)^2 ≤ (2+2/5*D)^2-4 := by
    linarith only [mul_nonneg (sub_nonneg.mpr hmin.le)
      (show 0 ≤ 49/125-156/625*D by linarith only [h])]
  have hng : 7/10+16/25*D < n := by
    by_contra! hno
    linarith only [hline,hbig,hres,mul_nonneg (sub_nonneg.mpr hno)
      (show 0 ≤ 7/10+16/25*D+n by linarith only [hd,hn])]
  have hd2 : 2*(D^2+1) ≤ (2+2/5*D)^2 := by
    linarith only [mul_nonneg (sub_nonneg.mpr h)
      (show 0 ≤ 23/25*(25/16+D)-4/5 by linarith only [hd])]
  have hsum : D ≤ p+q := by
    by_contra! hno
    linarith only [hbig,hd2,mul_nonneg h₁ h₂,mul_nonneg (sub_nonneg.mpr hno.le)
      (show 0 ≤ D+(p+q) by linarith only [hd,h₁,h₂])]
  have hstrong : D+1 < p+q := by
    by_contra! hno
    linarith only [hbig,hd2,mul_nonneg (sub_nonneg.mpr h₃) (sub_nonneg.mpr h₄),
      mul_nonneg (sub_nonneg.mpr hno) (show 0 ≤ p+q-D+1 by linarith only [hsum])]
  linarith only [hng,hstrong,hk,h]

/-- Factor the final comparison at D = 2. -/
theorem highRange {D : ℝ} (hd : 25/16 ≤ D) (hu : D ≤ 2) :
    2*(4 - 8/11*D*(2-D)) ≤ (2+(Real.sqrt 2-1)*D)^2 := by
  let k := Real.sqrt 2-1
  have hs : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
  have he : k^2 + 2*k = 1 := by unfold k; linarith only [hs]
  have hk : 207/500 < k := by
    unfold k
    nlinarith only [hs,Real.sqrt_nonneg 2]
  have hsmall : k^2 ≤ 43/250 := by linarith only [hk,he]
  have hp : 0 ≤ (16-11*k^2)*D-22 := by
    linarith only [hd,mul_le_mul_of_nonneg_right hsmall (show 0 ≤ D by linarith only [hd])]
  change _ ≤ (2+k*D)^2
  linarith only [mul_nonneg (sub_nonneg.mpr hu) hp,show (k^2+2*k)*D=1*D by rw [he]]

/-- The sharp inequality with the Euclidean length of the pair of diagonals. -/
theorem sharp {p q D n : ℝ}
    (h₁ : 0 ≤ p) (h₂ : 0 ≤ q) (h₃ : p ≤ D) (h₄ : q ≤ D)
    (hn : 0 ≤ n) (hD : D ≤ 2)
    (hres : 2*(p^2+q^2) ≤ 4+n^2) (hk : p+q+2+n ≤ 4*D)
    (hquad : p^2+q^2 ≤ 4-8/11*D*(2-D)) :
    2*(p^2+q^2) ≤ (2+(Real.sqrt 2-1)*D)^2 := by
  rcases le_or_gt (2*(p^2+q^2)) ((2+2/5*D)^2) with h|h
  · have hs : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
    have hlow : 2/5 ≤ Real.sqrt 2-1 := by nlinarith only [hs,Real.sqrt_nonneg 2]
    have hn' := mul_le_mul_of_nonneg_right hlow (h₁.trans h₃)
    linarith only [h,mul_nonneg (sub_nonneg.mpr hn')
      (show 0 ≤ (2+2/5*D)+(2+(Real.sqrt 2-1)*D) by linarith only [hn',h₁,h₃])]
  · have hd := lowRange h₁ h₂ h₃ h₄ hn hres hk h
    linarith only [hquad,highRange hd.le hD]

#print axioms traceCap
#print axioms barrierLower
#print axioms mixed
#print axioms coeff
#print axioms removeLinear
#print axioms onePair
#print axioms coefficientRange
#print axioms quadratic
#print axioms lowRange
#print axioms highRange
#print axioms sharp
end SharpCrossing
