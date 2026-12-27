import Brass.Base

noncomputable section
namespace Brass
open Finset Module
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Common (u b c : E) : Prop where
  left : QUnit u c
  right : QUnit u (c-b)

variable {u b c d : E}

theorem Common.flip (h : Common u b c) : Common u b (b-c) := by
  constructor
  · simpa only [neg_sub] using h.right.neg
  · have he : b-c-b = -c := by abel
    rw [he]; exact h.left.neg

theorem Common.translate (h : Common u b c) (a : ℝ) : Common u b (c+a•u) := by
  constructor
  · exact h.left.translate a
  · rw [show c+a•u-b=c-b+a•u by abel]
    exact h.right.translate a

theorem Common.not_flat (h : Common u b c) (B : QUnit u b) (t r : ℝ) :
    c ≠ t • b + r • u := by
  intro eq
  have h1 := B.lineCoeff (t:=t) (s:=r) (by rw [← eq]; exact h.left)
  have he : c-b = (t-1) • b + r • u := by rw [eq]; module
  have h2 := B.lineCoeff (t:=t-1) (s:=r) (by rw [← he]; exact h.right)
  rcases h1 with h1|h1 <;> rcases h2 with h2|h2 <;> linarith

theorem Common.ratio_right (C : Common u b c) (D : Common u b d) (B : QUnit u b)
    {l t r : ℝ} (eq : d = l • c + t • b + r • u) (h0 : 0 ≤ l) : 1 ≤ l := by
  by_contra! h
  obtain ⟨f,hf,hu,fd⟩ := D.left.eq
  have fb0 : 0 ≤ f b := by
    have e := D.right.le f hf hu
    rw [map_sub] at e
    linarith
  have fb1 := B.le f hf hu
  have fl := mul_le_mul_of_nonneg_left (C.left.le f hf hu) h0
  have de : l * f c + t * f b = 1 := by simpa [eq,hu] using fd
  have ht : 0 < t := by
    by_contra! t0
    linarith [mul_nonpos_of_nonpos_of_nonneg t0 fb0]
  have lt : 0 ≤ t-1+l := by linarith [mul_le_mul_of_nonneg_left fb1 ht.le]
  obtain ⟨g,hg,gu,ge⟩ := D.right.eq
  have gb0 : g b ≤ 0 := by
    rw [map_sub] at ge
    linarith [D.left.le g hg gu]
  have e : d-b = l • (c-b) + (t-1+l) • b + r • u := by rw [eq]; module
  have de' : l * g (c-b) + (t-1+l) * g b = 1 := by
    rw [e,map_add,map_add,map_smul,map_smul,map_smul,gu] at ge
    simpa only [smul_eq_mul,mul_zero,add_zero] using ge
  linarith [mul_nonpos_of_nonneg_of_nonpos lt gb0,
    mul_le_mul_of_nonneg_left (C.right.le g hg gu) h0]

theorem Common.ratio_abs (C : Common u b c) (D : Common u b d) (B : QUnit u b)
    {a t r : ℝ} (eq : d = a • c + t • b + r • u) : 1 ≤ |a| := by
  rcases le_total 0 a with ha|ha
  · rw [abs_of_nonneg ha]
    exact C.ratio_right D B eq ha
  · rw [abs_of_nonpos ha]
    apply C.flip.ratio_right D B (t:=t+a) (r:=r) _ (neg_nonneg.mpr ha)
    rw [eq]
    module

theorem Common.ratio (C : Common u b c) (D : Common u b d) (B : QUnit u b)
    {a t r : ℝ} (eq : d = a • c + t • b + r • u) : a = 1 ∨ a = -1 := by
  have low := C.ratio_abs D B eq
  have nz : 0 < |a| := by linarith
  have e : c = a⁻¹ • d + (-(a⁻¹*t)) • b + (-(a⁻¹*r)) • u := by
    rw [eq,smul_add,smul_add,inv_smul_smul₀ (abs_pos.mp nz)]
    module
  have h := D.ratio_abs C B e
  rw [abs_inv] at h
  have ub := mul_le_mul_of_nonneg_right h nz.le
  rw [one_mul,inv_mul_cancel₀ nz.ne'] at ub
  exact (abs_eq (by norm_num : (0:ℝ)≤1)).mp (le_antisymm ub low)

end Brass
