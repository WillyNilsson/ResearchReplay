import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace HodgeRationalTurn

/-- Multiplication in `ℚ(√(-c))` written in rational coordinates:
`(a,b)*(x,y) = (ax - c b y, a y + b x)`. -/
def cmul (c : ℚ) (p q : ℚ × ℚ) : ℚ × ℚ :=
  (p.1 * q.1 - c * p.2 * q.2, p.1 * q.2 + p.2 * q.1)

/-- Product of a list of pairs (starting from the unit `(1,0)`). -/
def cprod (c : ℚ) (L : List (ℚ × ℚ)) : ℚ × ℚ :=
  L.foldr (cmul c) (1, 0)

/-- Powers of `(1,t)`, written componentwise. -/
def P (c t : ℚ) : ℕ → ℚ × ℚ
  | 0 => (1, 0)
  | k + 1 => ((P c t k).1 - c * t * (P c t k).2, (P c t k).2 + t * (P c t k).1)

lemma cprod_replicate (c t : ℚ) (n : ℕ) :
    cprod c (List.replicate n (1, t)) = P c t n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    show cmul c (1, t) (cprod c (List.replicate k (1, t))) = P c t (k + 1)
    rw [ih]
    refine Prod.ext ?_ ?_
    · show (1:ℚ) * (P c t k).1 - c * t * (P c t k).2 = (P c t k).1 - c * t * (P c t k).2
      ring
    · show (1:ℚ) * (P c t k).2 + t * (P c t k).1 = (P c t k).2 + t * (P c t k).1
      ring

/-- Both crossing arguments: some power `(1,t)^n`, `n ≥ 2`, equals `(a,b)` with
`a < 0`, `b ≤ 0`, `-b < t(-a)`. -/
lemma crossing (c t : ℚ) (hc : 0 < c) (ht : 0 < t) :
    ∃ n a b, 2 ≤ n ∧ P c t n = (a, b) ∧ a < 0 ∧ b ≤ 0 ∧ -b < t * (-a) := by
  classical
  have hA : ∀ k, (P c t (k+1)).1 = (P c t k).1 - c * t * (P c t k).2 := fun k => rfl
  have hB : ∀ k, (P c t (k+1)).2 = (P c t k).2 + t * (P c t k).1 := fun k => rfl
  have hP0 : P c t 0 = (1, 0) := rfl
  -- Phase 1: a eventually becomes ≤ 0
  have ex1 : ∃ k, (P c t k).1 ≤ 0 := by
    by_contra hne
    push_neg at hne
    have ind : ∀ m : ℕ, t ≤ (P c t (m+1)).2 ∧ (P c t (m+1)).1 ≤ 1 - (m:ℚ) * (c*t*t) := by
      intro m
      induction m with
      | zero =>
        refine ⟨?_, ?_⟩
        · rw [hB 0, hP0]; simp
        · rw [hA 0, hP0]; simp
      | succ m ih =>
        obtain ⟨h1, h2⟩ := ih
        have hpos := hne (m+1)
        refine ⟨?_, ?_⟩
        · rw [hB (m+1)]
          have := mul_pos ht hpos
          linarith
        · rw [hA (m+1)]
          push_cast
          have : c*t*t ≤ c*t*(P c t (m+1)).2 :=
            mul_le_mul_of_nonneg_left h1 (le_of_lt (mul_pos hc ht))
          linarith
    have hctt : 0 < c*t*t := mul_pos (mul_pos hc ht) ht
    obtain ⟨M, hM⟩ := exists_nat_gt ((c*t*t)⁻¹)
    have h3 := mul_lt_mul_of_pos_right hM hctt
    rw [inv_mul_cancel₀ hctt.ne'] at h3
    have h4 := (ind M).2
    have h5 := hne (M+1)
    linarith
  obtain ⟨k1, hk1, hmin⟩ : ∃ k1, (P c t k1).1 ≤ 0 ∧ ∀ j < k1, 0 < (P c t j).1 :=
    ⟨Nat.find ex1, Nat.find_spec ex1, fun j hj => not_le.mp (Nat.find_min ex1 hj)⟩
  have hk1pos : 0 < k1 := by
    rcases Nat.eq_zero_or_pos k1 with h0 | h0
    · subst h0
      rw [hP0] at hk1
      norm_num at hk1
    · exact h0
  have hbt : ∀ j, j + 1 ≤ k1 → t ≤ (P c t (j+1)).2 := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [hB 0, hP0]; simp
    | succ j ih =>
      intro hj
      rw [hB (j+1)]
      have h1 := ih (by omega)
      have h2 := hmin (j+1) (by omega)
      have := mul_pos ht h2
      linarith
  have hbk1 : 0 < (P c t k1).2 := by
    have := hbt (k1 - 1) (by omega)
    rw [show k1 - 1 + 1 = k1 by omega] at this
    linarith
  -- Phase 2: b eventually becomes ≤ 0
  have ex2 : ∃ m, (P c t (k1+m)).2 ≤ 0 := by
    by_contra hne
    push_neg at hne
    have hα : (P c t (k1+1)).1 < 0 := by
      rw [hA k1]
      have := mul_pos (mul_pos hc ht) hbk1
      linarith
    have ind : ∀ m : ℕ, (P c t (k1+1+m)).1 ≤ (P c t (k1+1)).1 ∧
        (P c t (k1+1+m)).2 ≤ (P c t (k1+1)).2 + (m:ℚ) * (t * (P c t (k1+1)).1) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        obtain ⟨h1, h2⟩ := ih
        have hbpos : 0 < (P c t (k1+1+m)).2 := by
          have := hne (1+m)
          rwa [← Nat.add_assoc] at this
        rw [show k1 + 1 + (m+1) = k1 + 1 + m + 1 by omega]
        refine ⟨?_, ?_⟩
        · rw [hA (k1+1+m)]
          have := mul_pos (mul_pos hc ht) hbpos
          linarith
        · rw [hB (k1+1+m)]
          push_cast
          have : t * (P c t (k1+1+m)).1 ≤ t * (P c t (k1+1)).1 :=
            mul_le_mul_of_nonneg_left h1 ht.le
          linarith
    have hγ : 0 < t * (-(P c t (k1+1)).1) := mul_pos ht (neg_pos.mpr hα)
    obtain ⟨M, hM⟩ := exists_nat_gt ((P c t (k1+1)).2 * (t * (-(P c t (k1+1)).1))⁻¹)
    have h3 := mul_lt_mul_of_pos_right hM hγ
    have h4 : (P c t (k1+1)).2 * (t * (-(P c t (k1+1)).1))⁻¹ * (t * (-(P c t (k1+1)).1))
        = (P c t (k1+1)).2 := by
      rw [mul_assoc, inv_mul_cancel₀ hγ.ne', mul_one]
    rw [h4] at h3
    have h5 := (ind M).2
    have h6 : 0 < (P c t (k1+1+M)).2 := by
      have := hne (1+M)
      rwa [← Nat.add_assoc] at this
    linarith
  obtain ⟨m2, hm2, hmin2⟩ : ∃ m2, (P c t (k1+m2)).2 ≤ 0 ∧ ∀ j < m2, 0 < (P c t (k1+j)).2 :=
    ⟨Nat.find ex2, Nat.find_spec ex2, fun j hj => not_le.mp (Nat.find_min ex2 hj)⟩
  have hm2pos : 0 < m2 := by
    rcases Nat.eq_zero_or_pos m2 with h0 | h0
    · subst h0
      rw [Nat.add_zero] at hm2
      linarith
    · exact h0
  have haneg : ∀ j, j < m2 → (P c t (k1+j)).1 ≤ 0 := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [Nat.add_zero]
      exact hk1
    | succ j ih =>
      intro hj
      rw [show k1 + (j+1) = k1 + j + 1 by omega, hA (k1+j)]
      have h1 := ih (by omega)
      have h2 := hmin2 j (by omega)
      have := mul_pos (mul_pos hc ht) h2
      linarith
  have hprevb : 0 < (P c t (k1+(m2-1))).2 := hmin2 _ (by omega)
  have hpreva : (P c t (k1+(m2-1))).1 ≤ 0 := haneg _ (by omega)
  have hidx : k1 + m2 = k1 + (m2-1) + 1 := by omega
  have e1 := hA (k1+(m2-1))
  have e2 := hB (k1+(m2-1))
  rw [← hidx] at e1 e2
  refine ⟨k1+m2, (P c t (k1+m2)).1, (P c t (k1+m2)).2, by omega, rfl, ?_, hm2, ?_⟩
  · rw [e1]
    have := mul_pos (mul_pos hc ht) hprevb
    linarith
  · rw [e1, e2]
    have := mul_pos (mul_pos (mul_pos hc ht) ht) hprevb
    linarith

-- Scope: for every rational c > 0 and cone width h > 0 there is a list of at least three
-- rational pairs (a,b) with a > 0, |b| < h*a, whose product under
-- (a,b)*(x,y) = (ax - cby, ay + bx) is exactly (-1,0).  Fully proved (both crossings).
theorem exact_cancellation (c h : ℚ) (hc : 0 < c) (hh : 0 < h) :
    ∃ L : List (ℚ × ℚ), 3 ≤ L.length ∧ (∀ p ∈ L, 0 < p.1 ∧ |p.2| < h * p.1) ∧
      cprod c L = (-1, 0) := by
  have ht : 0 < h/2 := by linarith
  have hth : h/2 < h := by linarith
  obtain ⟨n, a, b, hn, hP, ha, hb, hab⟩ := crossing c (h/2) hc ht
  have hNpos : 0 < a*a + c*b*b := by
    have h1 : 0 < a*a := mul_pos_of_neg_of_neg ha ha
    have h2 : 0 ≤ c*b*b := by
      rw [mul_assoc]; exact mul_nonneg hc.le (mul_self_nonneg b)
    linarith
  have hinv : 0 < (a*a + c*b*b)⁻¹ := inv_pos.mpr hNpos
  have key : (a*a + c*b*b) * (a*a + c*b*b)⁻¹ = 1 := mul_inv_cancel₀ hNpos.ne'
  refine ⟨((-a) * (a*a + c*b*b)⁻¹, b * (a*a + c*b*b)⁻¹) :: List.replicate n (1, h/2),
    ?_, ?_, ?_⟩
  · simp only [List.length_cons, List.length_replicate]
    omega
  · intro p hp
    rcases List.mem_cons.mp hp with hq | hr
    · subst hq
      refine ⟨mul_pos (neg_pos.mpr ha) hinv, ?_⟩
      show |b * (a*a + c*b*b)⁻¹| < h * (-a * (a*a + c*b*b)⁻¹)
      rw [abs_mul, abs_of_pos hinv, abs_of_nonpos hb]
      have h1 : -b < h * (-a) := by
        have := mul_lt_mul_of_pos_right hth (neg_pos.mpr ha)
        linarith
      have h2 := mul_lt_mul_of_pos_right h1 hinv
      linarith
    · have := List.eq_of_mem_replicate hr
      subst this
      refine ⟨by norm_num, ?_⟩
      show |h/2| < h * 1
      rw [abs_of_pos ht]
      linarith
  · show cmul c _ (cprod c (List.replicate n (1, h/2))) = (-1, 0)
    rw [cprod_replicate, hP]
    refine Prod.ext ?_ ?_
    · show -a * (a*a + c*b*b)⁻¹ * a - c * (b * (a*a + c*b*b)⁻¹) * b = -1
      linear_combination (-1:ℚ) * key
    · show -a * (a*a + c*b*b)⁻¹ * b + b * (a*a + c*b*b)⁻¹ * a = 0
      ring

end HodgeRationalTurn

#print axioms HodgeRationalTurn.exact_cancellation
