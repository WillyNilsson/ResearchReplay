import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

namespace QGameCore

variable {I : Type} [Fintype I]

def Pos (x y b : ℝ) : Prop := 0 ≤ x ∧ 0 ≤ y ∧ b^2 ≤ x*y

def Law (w : ℝ) (P Q H : I → ℝ) : Prop :=
  (∀ i, Pos (P i) (Q i) (H i)) ∧ (∑ i, P i = 1) ∧ (∑ i, Q i = 1) ∧ (∑ i, H i = w)

noncomputable def score (f g P Q : I → ℝ) : ℝ := ∑ i, (f i * P i + g i * Q i)

def play (w : ℝ) (f g : I → ℝ) (t : ℝ) : Prop :=
  ∃ P Q H, Law w P Q H ∧ t ≤ score f g P Q

/-- Pos is closed under addition (cross-term AM-GM). -/
theorem pos_add {x y b x' y' b' : ℝ} (h : Pos x y b) (h' : Pos x' y' b') :
    Pos (x + x') (y + y') (b + b') := by
  unfold Pos at *
  obtain ⟨hx, hy, hb⟩ := h
  obtain ⟨hx', hy', hb'⟩ := h'
  have e1 : b^2 * b'^2 ≤ (x*y)*(x'*y') :=
    mul_le_mul hb hb' (sq_nonneg _) (mul_nonneg hx hy)
  have e2 : 4*((x*y)*(x'*y')) ≤ (x*y'+x'*y)^2 := by
    nlinarith [sq_nonneg (x*y'-x'*y)]
  have hS : 0 ≤ x*y'+x'*y := add_nonneg (mul_nonneg hx hy') (mul_nonneg hx' hy)
  have h1 : (2*b*b')^2 ≤ (x*y'+x'*y)^2 := by nlinarith
  have h2 : 2*b*b' ≤ x*y'+x'*y := by
    by_contra hc
    have hc' := not_le.mp hc
    nlinarith
  refine ⟨add_nonneg hx hx', add_nonneg hy hy', ?_⟩
  nlinarith

/-- Pos is closed under nonnegative scaling. -/
theorem pos_smul {c x y b : ℝ} (hc : 0 ≤ c) (h : Pos x y b) : Pos (c*x) (c*y) (c*b) := by
  unfold Pos at *
  obtain ⟨hx, hy, hb⟩ := h
  refine ⟨mul_nonneg hc hx, mul_nonneg hc hy, ?_⟩
  have := mul_le_mul_of_nonneg_left hb (sq_nonneg c)
  nlinarith

/-- Pos is closed under finite sums. -/
theorem pos_sum {J : Type} (s : Finset J) (x y b : J → ℝ)
    (h : ∀ i ∈ s, Pos (x i) (y i) (b i)) :
    Pos (∑ i ∈ s, x i) (∑ i ∈ s, y i) (∑ i ∈ s, b i) := by
  classical
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro _
    simp only [Finset.sum_empty]
    unfold Pos
    exact ⟨le_refl _, le_refl _, by norm_num⟩
  · intro a s ha ih h
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
    exact pos_add (h a (Finset.mem_insert_self a s))
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

/-- Any law forces |w| ≤ 1. -/
theorem law_abs_le {w : ℝ} {P Q H : I → ℝ} (hL : Law w P Q H) : |w| ≤ 1 := by
  unfold Law at hL
  obtain ⟨hpos, hP, hQ, hH⟩ := hL
  have hs := pos_sum Finset.univ P Q H (fun i _ => hpos i)
  unfold Pos at hs
  obtain ⟨_, _, h3⟩ := hs
  rw [hP, hQ, hH] at h3
  rw [abs_le]
  constructor <;> nlinarith

/-- Shrinking the overlap in absolute value preserves the marginals. -/
theorem law_shrink {w v : ℝ} {P Q H : I → ℝ} (hL : Law w P Q H) (hv : |v| ≤ |w|) :
    ∃ H' : I → ℝ, Law v P Q H' := by
  unfold Law at *
  obtain ⟨hpos, hP, hQ, hH⟩ := hL
  by_cases hw : w = 0
  · have hv0 : v = 0 := by
      rw [hw, abs_zero] at hv
      exact abs_eq_zero.mp (le_antisymm hv (abs_nonneg v))
    refine ⟨fun _ => 0, fun i => ?_, hP, hQ, ?_⟩
    · show Pos (P i) (Q i) 0
      have := hpos i
      unfold Pos at *
      obtain ⟨h1, h2, _⟩ := this
      exact ⟨h1, h2, by nlinarith [mul_nonneg h1 h2]⟩
    · show ∑ _i : I, (0:ℝ) = v
      simp [hv0]
  · have hw' : w ≠ 0 := hw
    obtain ⟨r, hr⟩ : ∃ r : ℝ, r = v / w := ⟨_, rfl⟩
    have hrw : r * w = v := by rw [hr]; field_simp
    have hw2 : 0 < w^2 := lt_of_le_of_ne (sq_nonneg w) (Ne.symm (pow_ne_zero 2 hw'))
    have hvw : v^2 ≤ w^2 := by
      have e1 : v^2 = |v|^2 := (sq_abs v).symm
      have e2 : w^2 = |w|^2 := (sq_abs w).symm
      nlinarith [abs_nonneg v]
    have hr2 : r^2 ≤ 1 := by
      have : r^2 * w^2 = v^2 := by rw [← hrw]; ring
      by_contra hc
      have hc' := not_le.mp hc
      nlinarith
    refine ⟨fun i => r * H i, fun i => ?_, hP, hQ, ?_⟩
    · show Pos (P i) (Q i) (r * H i)
      have := hpos i
      unfold Pos at *
      obtain ⟨h1, h2, h3⟩ := this
      refine ⟨h1, h2, ?_⟩
      have := mul_le_mul_of_nonneg_right hr2 (sq_nonneg (H i))
      nlinarith
    · show ∑ i, r * H i = v
      rw [← Finset.mul_sum, hH, hrw]

/-- play is monotone: smaller |overlap| and lower target. -/
theorem play_mono {w v : ℝ} {f g : I → ℝ} {t s : ℝ} (h : play w f g t)
    (hv : |v| ≤ |w|) (hs : s ≤ t) : play v f g s := by
  unfold play at h ⊢
  obtain ⟨P, Q, H, hL, ht⟩ := h
  obtain ⟨H', hL'⟩ := law_shrink hL hv
  exact ⟨P, Q, H', hL', le_trans hs ht⟩

/-- The constant guess i realizes f i + g i whenever |w| ≤ 1. -/
theorem play_const (w : ℝ) (f g : I → ℝ) (i : I) (hw : |w| ≤ 1) :
    play w f g (f i + g i) := by
  classical
  have hw2 : w^2 ≤ 1 := by
    have h0 := abs_nonneg w
    have : w^2 = |w|^2 := (sq_abs w).symm
    nlinarith
  unfold play
  unfold Law
  refine ⟨fun j => if j = i then 1 else 0, fun j => if j = i then 1 else 0,
    fun j => if j = i then w else 0, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro j
    show Pos (if j = i then (1:ℝ) else 0) (if j = i then (1:ℝ) else 0)
      (if j = i then w else 0)
    unfold Pos
    refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> nlinarith
  · show ∑ j, (if j = i then (1:ℝ) else 0) = 1
    simp
  · show ∑ j, (if j = i then (1:ℝ) else 0) = 1
    simp
  · show ∑ j, (if j = i then w else 0) = w
    simp
  · show f i + g i ≤ ∑ j, (f j * (if j = i then (1:ℝ) else 0)
      + g j * (if j = i then (1:ℝ) else 0))
    rw [Finset.sum_add_distrib]
    simp [mul_boole, Finset.sum_ite_eq', Finset.sum_ite_eq]

theorem sum_comb (a b : ℝ) (X Y : I → ℝ) :
    ∑ i, (a * X i + b * Y i) = a * ∑ i, X i + b * ∑ i, Y i := by
  rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]

theorem score_comb (f g : I → ℝ) (a b : ℝ) (P₁ P₂ Q₁ Q₂ : I → ℝ) :
    score f g (fun i => a * P₁ i + b * P₂ i) (fun i => a * Q₁ i + b * Q₂ i)
      = a * score f g P₁ Q₁ + b * score f g P₂ Q₂ := by
  simp only [score]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

/-- Convex combination of two attainable (overlap, target) pairs is attainable. -/
theorem play_convex {w₁ w₂ t₁ t₂ a : ℝ} {f g : I → ℝ} (h₁ : play w₁ f g t₁)
    (h₂ : play w₂ f g t₂) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    play (a*w₁ + (1-a)*w₂) f g (a*t₁ + (1-a)*t₂) := by
  unfold play at h₁ h₂ ⊢
  unfold Law at h₁ h₂ ⊢
  obtain ⟨P₁, Q₁, H₁, ⟨hpos₁, hP₁, hQ₁, hH₁⟩, ht₁⟩ := h₁
  obtain ⟨P₂, Q₂, H₂, ⟨hpos₂, hP₂, hQ₂, hH₂⟩, ht₂⟩ := h₂
  have hb : 0 ≤ 1 - a := by linarith
  refine ⟨fun i => a * P₁ i + (1-a) * P₂ i, fun i => a * Q₁ i + (1-a) * Q₂ i,
    fun i => a * H₁ i + (1-a) * H₂ i,
    ⟨fun i => pos_add (pos_smul ha0 (hpos₁ i)) (pos_smul hb (hpos₂ i)), ?_, ?_, ?_⟩, ?_⟩
  · show ∑ i, (a * P₁ i + (1-a) * P₂ i) = 1
    rw [sum_comb, hP₁, hP₂]; ring
  · show ∑ i, (a * Q₁ i + (1-a) * Q₂ i) = 1
    rw [sum_comb, hQ₁, hQ₂]; ring
  · show ∑ i, (a * H₁ i + (1-a) * H₂ i) = a*w₁ + (1-a)*w₂
    rw [sum_comb, hH₁, hH₂]
  · rw [score_comb f g a (1-a) P₁ P₂ Q₁ Q₂]
    have k1 := mul_le_mul_of_nonneg_left ht₁ ha0
    have k2 := mul_le_mul_of_nonneg_left ht₂ hb
    linarith

/-- Convex combination followed by decreasing |overlap| and lowering the target. -/
theorem play_convex_mono {w₁ w₂ t₁ t₂ a v s : ℝ} {f g : I → ℝ} (h₁ : play w₁ f g t₁)
    (h₂ : play w₂ f g t₂) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hv : |v| ≤ |a*w₁ + (1-a)*w₂|) (hs : s ≤ a*t₁ + (1-a)*t₂) : play v f g s :=
  play_mono (play_convex h₁ h₂ ha0 ha1) hv hs

end QGameCore

#print axioms QGameCore.pos_add
#print axioms QGameCore.pos_smul
#print axioms QGameCore.pos_sum
#print axioms QGameCore.law_abs_le
#print axioms QGameCore.law_shrink
#print axioms QGameCore.play_mono
#print axioms QGameCore.play_const
#print axioms QGameCore.play_convex
#print axioms QGameCore.play_convex_mono
