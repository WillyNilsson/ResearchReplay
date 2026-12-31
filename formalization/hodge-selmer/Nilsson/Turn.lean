module

public import Nilsson.Forms

/-!
# Rational parameters for the cyclic cancellation

Use the first crossing of the imaginary axis and double the exponent.
The resulting power lies in a narrow cone about the negative real ray.
The rational solution of the perturbed system follows from the signs of
three minors, with perturbation denominator congruent to one mod p.
-/

@[expose] public section
namespace Nilsson.Cyclic

open Filter Topology

/-- Two rational coordinates of the j-th power of 1+t y. -/
def turn (c t : ℚ) : ℕ → ℚ × ℚ
  | 0 => (1,0)
  | j+1 => let z := turn c t j; (z.1-c*t*z.2, z.2+t*z.1)

theorem crossing (c t : ℚ) (hc : 0 < c) (ht : 0 < t) :
    ∃ j, 0 < j ∧ (turn c t j).1 ≤ 0 ∧ 0 < (turn c t j).2 ∧
      -(turn c t j).1 ≤ c*t*(turn c t j).2 := by
  have drift : ∃ j, (turn c t j).1 ≤ 0 := by
    by_contra! h
    have low (j : ℕ) : t ≤ (turn c t (j+1)).2 := by
      induction j with
      | zero => simp [turn]
      | succ j ih =>
        exact ih.trans (le_add_of_nonneg_right (mul_pos ht (h (j+1))).le)
    have bound (j : ℕ) : (turn c t (j+1)).1 ≤ 1 - (j:ℚ)*(c*t*t) := by
      induction j with
      | zero => simp [turn]
      | succ j ih =>
        rw [turn, Nat.cast_succ]
        dsimp only
        linarith only [ih, mul_le_mul_of_nonneg_left (low j) (mul_pos hc ht).le]
    obtain ⟨j,hj⟩ := exists_nat_gt (1/(c*t*t))
    have hj' := (div_lt_iff₀ (by positivity : 0 < c*t*t)).mp hj
    linarith only [h (j+1), bound j, hj']
  let m := Nat.find drift
  have hm : (turn c t m).1 ≤ 0 := Nat.find_spec drift
  have hp (j) (hj : j < m) : 0 < (turn c t j).1 :=
    lt_of_not_ge (Nat.find_min drift hj)
  have hi (j) (hj : j ≤ m) : 0 ≤ (turn c t j).2 := by
    induction j with
    | zero => exact le_rfl
    | succ j ih => exact add_nonneg (ih (by omega)) (mul_pos ht (hp j hj)).le
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by
    intro he; rw [he] at hm; exact not_le.mpr one_pos hm)
  have hpre := hp k (by omega)
  have him := hi k (by omega)
  refine ⟨m, by omega, hm, ?_, ?_⟩
  · rw [hk]
    exact add_pos_of_nonneg_of_pos him (mul_pos ht hpre)
  · rw [hk, turn]
    dsimp only
    linarith only [hpre, mul_pos (mul_pos hc ht) (mul_pos ht hpre)]

def width (c t : ℚ) (j : ℕ) := c*(turn c t j).2^2 - (turn c t j).1^2
def height (c t : ℚ) (j : ℕ) := 2*(turn c t j).1*(turn c t j).2

/-- A power in the opposite open cone, by squaring at the first crossing. -/
theorem opposite (c D E : ℚ) (hc : 0 < c) (hD : 0 < D) (hE : 0 < E) :
    ∃ (j : ℕ) (t : ℚ), 0 < j ∧ 0 < t ∧ D*t < E ∧ 0 < width c t j ∧
      -(E * width c t j) < D * height c t j ∧ D * height c t j < E * width c t j := by
  obtain ⟨t, ht, hu⟩ := exists_between
    (by positivity : 0 < min (E/(4*D)) (min 1 (1/(2*c))))
  obtain ⟨htD, ht1, htc⟩ := (show t < E/(4*D) ∧ t < 1 ∧ t < 1/(2*c) by
    simpa only [lt_min_iff] using hu)
  have h₁ := (lt_div_iff₀ (by positivity : 0 < 4*D)).mp htD
  have h₂ := (lt_div_iff₀ (by positivity : 0 < 2*c)).mp htc
  obtain ⟨j,hj,hx,hb,hs⟩ := crossing c t hc ht
  refine ⟨j,t,hj,ht,by linarith only [h₁,hE],?_⟩
  unfold width height
  set x := (turn c t j).1
  set b := (turn c t j).2
  have hc' : 2*c*t^2 < 1 := by linarith only [h₂, mul_lt_mul_of_pos_left ht1 (mul_pos
    (mul_pos zero_lt_two hc) ht)]
  have hs' : 2*x^2 < c*b^2 := by
    have h := mul_lt_mul_of_pos_right hc' (mul_pos hc (sq_pos_of_pos hb))
    have hsq := pow_le_pow_left₀ (neg_nonneg.mpr hx) hs 2
    linarith only [h, hsq]
  have hw : 0 < c*b^2 - x^2 := by linarith only [hs', sq_nonneg x]
  refine ⟨hw, ?_, ?_⟩
  · linarith only [mul_lt_mul_of_pos_right h₁ (mul_pos hc (sq_pos_of_pos hb)),
      mul_le_mul_of_nonneg_right hs (mul_pos hD hb).le,
      mul_lt_mul_of_pos_left hs' hE]
  · exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos hD.le
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos zero_lt_two.le hx) hb.le))
      (mul_pos hE hw)

theorem turn_value {S : Type*} [CommRing S] [Algebra ℚ S]
    (y : S) (c t : ℚ) (hy : y^2 = algebraMap ℚ S (-c)) (j : ℕ) :
    coord y 1 t ^ j = coord y (turn c t j).1 (turn c t j).2 := by
  induction j with
  | zero => simp [turn, coord]
  | succ j ih =>
    rw [pow_succ', ih, coord_mul _ _ hy, turn]
    simp

theorem doubled_value {S : Type*} [CommRing S] [Algebra ℚ S]
    (y : S) (c t : ℚ) (hy : y^2 = algebraMap ℚ S (-c)) (j : ℕ) :
    coord y 1 t ^ (j+j) = coord y (-(width c t j)) (height c t j) := by
  rw [pow_add, turn_value _ _ _ hy, coord_mul _ _ hy, width, height]
  congr 1 <;> ring

def epsilon (p n : ℕ) : ℚ := ((p:ℚ)*n+1)⁻¹

theorem positive_epsilon (p n : ℕ) : 0 < epsilon p n := by unfold epsilon; positivity

theorem nearby (p : ℕ) (hp : 0 < p) (P : ℚ → Prop)
    (h : ∀ᶠ t in 𝓝 0, P t) : ∃ n, P (epsilon p n) := by
  obtain ⟨l,r,⟨hl,hr⟩,hball⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
  obtain ⟨n, hn⟩ := exists_nat_gt r⁻¹
  have h₁ : (1:ℚ) ≤ p := by exact_mod_cast hp
  have h₂ : r⁻¹ < (p:ℚ)*n+1 := by
    linarith only [hn, mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α := ℚ) n)]
  refine ⟨n, hball (show epsilon p n ∈ Set.Ioo l r from ⟨hl.trans (positive_epsilon p n), ?_⟩)⟩
  exact (inv_lt_comm₀ (by positivity : (0:ℚ) < p*n+1) hr).mpr h₂

/-- Solve the perturbed two-coordinate system with positive rational
unknowns at a positive reciprocal of the prescribed congruence form. -/
theorem solve (p : ℕ) (hp : 0 < p)
    (a b c d r s : ℚ → ℚ)
    (ha : ContinuousAt a 0) (hb : ContinuousAt b 0) (hc : ContinuousAt c 0)
    (hd : ContinuousAt d 0) (hr : ContinuousAt r 0) (hs : ContinuousAt s 0)
    (hdet : 0 < a 0 * d 0 - b 0 * c 0) (hx : 0 < b 0 * s 0 - d 0 * r 0)
    (hy : 0 < c 0 * r 0 - a 0 * s 0) :
    ∃ n : ℕ, ∃ x y : ℚ, 0 < x ∧ 0 < y ∧
      let t := epsilon p n
      (a t*x + b t*y + r t = 0) ∧ (c t*x + d t*y + s t = 0) := by
  have h₁ := ((ha.mul hd).sub (hb.mul hc)).eventually (lt_mem_nhds hdet)
  have h₂ := ((hb.mul hs).sub (hd.mul hr)).eventually (lt_mem_nhds hx)
  have h₃ := ((hc.mul hr).sub (ha.mul hs)).eventually (lt_mem_nhds hy)
  obtain ⟨n,hD,hX,hY⟩ := nearby p hp _ (h₁.and (h₂.and h₃))
  let t := epsilon p n
  let Δ := a t * d t - b t * c t
  change 0 < Δ at hD
  refine ⟨n, (b t*s t-d t*r t)/Δ, (c t*r t-a t*s t)/Δ,
    div_pos hX hD, div_pos hY hD, ?_⟩
  dsimp only
  constructor <;> field_simp <;> dsimp [t, Δ] <;> ring

end Nilsson.Cyclic

#print axioms Nilsson.Cyclic.opposite
#print axioms Nilsson.Cyclic.solve
